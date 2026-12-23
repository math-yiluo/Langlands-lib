import Langlands.Group.UnitaryChevalley
import Langlands.Group.Mostow.LieAlgebra
import Langlands.Group.FormSelfAdjointMean
import Langlands.Endoscopy.Data.OutComplexLie
import Langlands.Endoscopy.Data.OutCentralizerCore
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus

/-! # The identity component of a self-adjoint polynomially defined matrix group -/

noncomputable section

set_option autoImplicit false

open Matrix MvPolynomial NormedSpace Langlands.LinearLieGroup
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
  Langlands.Group.AlgebraicPolar Langlands.Group.FormSelfAdjointMean
open Langlands.Group.CompactMatrixZariski
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.OutKernel
open scoped ComplexOrder

namespace Langlands.Group.SelfAdjointIdentityComponent

section ZariskiClosure

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinate change exchanging the entries with the inverse entries. -/
def swap : Coordinate ι → Coordinate ι
  | .entry i j => .inverseEntry i j
  | .inverseEntry i j => .entry i j

theorem eval_rename_swap (g : GL ι ℂ) (p : MvPolynomial (Coordinate ι) ℂ) :
    eval (values g) (rename swap p) = eval (values g⁻¹) p := by
  rw [eval_rename]
  refine congrArg (fun f => eval f p) (funext fun c => ?_)
  cases c with
  | entry i j => rfl
  | inverseEntry i j => simp [swap, values]

/-- Evaluation of a polynomial at a right translate `x * h` is evaluation of another polynomial
at `x`. -/
theorem exists_eval_mul_right (h : GL ι ℂ) (p : MvPolynomial (Coordinate ι) ℂ) :
    ∃ q : MvPolynomial (Coordinate ι) ℂ, ∀ x : GL ι ℂ,
      eval (values x) q = eval (values (x * h)) p := by
  refine ⟨rename swap (leftTranslate h⁻¹ (rename swap p)), fun x => ?_⟩
  rw [eval_rename_swap, eval_leftTranslate, eval_rename_swap, _root_.mul_inv_rev, inv_inv, inv_inv]

/-- The Zariski closure of a subgroup of `GL_ι(ℂ)`: the common zeros of the polynomials in the
entries and the inverse entries that vanish on it. -/
def zariskiClosure (A : Subgroup (GL ι ℂ)) : Subgroup (GL ι ℂ) where
  carrier := {g | ∀ p : MvPolynomial (Coordinate ι) ℂ,
    (∀ a ∈ A, eval (values a) p = 0) → eval (values g) p = 0}
  one_mem' := fun p hp => hp 1 A.one_mem
  mul_mem' := by
    intro g h hg hh p hp
    -- First, `A * h` lies in the closure.
    have hAh : ∀ a ∈ A, ∀ q : MvPolynomial (Coordinate ι) ℂ,
        (∀ b ∈ A, eval (values b) q = 0) → eval (values (a * h)) q = 0 := by
      intro a ha q hq
      rw [← eval_leftTranslate]
      refine hh _ fun c hc => ?_
      rw [eval_leftTranslate]
      exact hq _ (A.mul_mem ha hc)
    obtain ⟨q, hq⟩ := exists_eval_mul_right h p
    rw [← hq]
    exact hg q fun a ha => by rw [hq]; exact hAh a ha p hp
  inv_mem' := by
    intro g hg p hp
    rw [← eval_rename_swap]
    exact hg _ fun a ha => by rw [eval_rename_swap]; exact hp _ (A.inv_mem ha)

theorem mem_zariskiClosure {A : Subgroup (GL ι ℂ)} {g : GL ι ℂ} :
    g ∈ zariskiClosure A ↔ ∀ p : MvPolynomial (Coordinate ι) ℂ,
      (∀ a ∈ A, eval (values a) p = 0) → eval (values g) p = 0 :=
  Iff.rfl

theorem le_zariskiClosure (A : Subgroup (GL ι ℂ)) : A ≤ zariskiClosure A :=
  fun a ha _ hp => hp a ha

theorem isPolynomiallyDefined_zariskiClosure (A : Subgroup (GL ι ℂ)) :
    IsPolynomiallyDefined (zariskiClosure A) :=
  ⟨{p | ∀ a ∈ A, eval (values a) p = 0}, fun _ => Iff.rfl⟩

theorem zariskiClosure_le {A B : Subgroup (GL ι ℂ)} (hB : IsPolynomiallyDefined B) (h : A ≤ B) :
    zariskiClosure A ≤ B := by
  obtain ⟨S, hS⟩ := hB
  intro g hg
  rw [hS]
  exact fun p hp => hg p fun a ha => (hS a).mp (h ha) p hp

end ZariskiClosure

section IdentityComponent

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ

theorem identityComponent_mono {A B : Subgroup (GL (Fin n) ℂ)} (h : A ≤ B) :
    identityComponent A ≤ identityComponent B := by
  rintro _ ⟨a, ha, rfl⟩
  let φ : A → B := fun x => ⟨x, h x.2⟩
  have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
  have hφ1 : φ 1 = 1 := rfl
  have h' := hφ.image_connectedComponent_subset (1 : A) ⟨a, ha, rfl⟩
  rw [hφ1] at h'
  exact Subgroup.mem_map.mpr ⟨φ a, h', rfl⟩

/-- A real multiple of an element of the Lie algebra of a subgroup stable under conjugate
transpose has its conjugate transpose in the Lie algebra. -/
theorem conjTranspose_mem_lieSubmodule {Z : Subgroup (GL (Fin n) ℂ)}
    (hZc : IsClosed (Z : Set (GL (Fin n) ℂ))) (hZs : ∀ g ∈ Z, star g ∈ Z) {X : 𝕄}
    (hX : X ∈ lieSubmodule Z hZc) : Xᴴ ∈ lieSubmodule Z hZc := by
  intro t
  have h := hZs _ (hX t)
  rwa [star_expUnit, conjTranspose_smul, star_trivial] at h

/-- **The identity component of a self-adjoint polynomially defined group.** Let `Z ≤ GL_n(ℂ)`
be polynomially defined and stable under conjugate transpose. Its identity component is the
Zariski closure of the identity component of its unitary part `Z ∩ U(n)`. -/
theorem identityComponent_eq_zariskiClosure (Z : Subgroup (GL (Fin n) ℂ))
    (hZ : IsPolynomiallyDefined Z) (hZs : ∀ g ∈ Z, star g ∈ Z) :
    identityComponent Z = zariskiClosure (identityComponent (Z ⊓ unitaryUnits n)) := by
  have hZc : IsClosed (Z : Set (GL (Fin n) ℂ)) := Mostow.isClosed_of_isPolynomiallyDefined Z hZ
  set K := Z ⊓ unitaryUnits n with hKdef
  set K0 := identityComponent K with hK0def
  set V := zariskiClosure K0 with hVdef
  have hKc : IsClosed (K : Set (GL (Fin n) ℂ)) := by
    rw [hKdef, Subgroup.coe_inf]
    exact hZc.inter isCompact_unitaryUnits.isClosed
  have hKcpt : IsCompact (K : Set (GL (Fin n) ℂ)) :=
    isCompact_unitaryUnits.of_isClosed_subset hKc fun _ h => h.2
  have hK0 : IsCompact (K0 : Set (GL (Fin n) ℂ)) :=
    hKcpt.of_isClosed_subset (isClosed_identityComponent hKc) (identityComponent_le K)
  have hK0K : K0 ≤ K := identityComponent_le K
  have hK0V : K0 ≤ V := le_zariskiClosure K0
  have hVZ : V ≤ Z := zariskiClosure_le hZ (hK0K.trans inf_le_left)
  have hVpoly : IsPolynomiallyDefined V := isPolynomiallyDefined_zariskiClosure K0
  have hVc : IsClosed (V : Set (GL (Fin n) ℂ)) := Mostow.isClosed_of_isPolynomiallyDefined V hVpoly
  -- Skew-Hermitian elements of the Lie algebra of `Z` lie in the Lie algebra of `V`.
  have hskew : ∀ X ∈ lieSubmodule Z hZc, Xᴴ = -X → X ∈ lieSubmodule V hVc := by
    intro X hX hXs t
    have hK : ∀ s : ℝ, expUnit 𝕄 (s • X) ∈ K := fun s =>
      ⟨hX s, expUnit_mem_unitaryUnits (by rw [conjTranspose_smul, hXs, smul_neg, star_trivial])⟩
    exact hK0V (expUnit_smul_mem_identityComponent hK t)
  -- The Lie algebra of `Z` lies in that of `V`.
  have hlie : ∀ Y ∈ lieSubmodule Z hZc, Y ∈ lieSubmodule V hVc := by
    intro Y hY
    have hYs := conjTranspose_mem_lieSubmodule hZc hZs hY
    have hA : (1 / 2 : ℝ) • (Y - Yᴴ) ∈ lieSubmodule Z hZc :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hY hYs)
    have hB : (1 / 2 : ℝ) • (Y + Yᴴ) ∈ lieSubmodule Z hZc :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hY hYs)
    have hIB := smul_I_mem_lieSubmodule Z hZ hZc _ hB
    have hAs : ((1 / 2 : ℝ) • (Y - Yᴴ))ᴴ = -((1 / 2 : ℝ) • (Y - Yᴴ)) := by
      rw [conjTranspose_smul, star_trivial, conjTranspose_sub, conjTranspose_conjTranspose,
        ← smul_neg, neg_sub]
    have hBs : ((1 / 2 : ℝ) • (Y + Yᴴ))ᴴ = (1 / 2 : ℝ) • (Y + Yᴴ) := by
      rw [conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose,
        add_comm]
    have hIBs : (Complex.I • (1 / 2 : ℝ) • (Y + Yᴴ))ᴴ = -(Complex.I • (1 / 2 : ℝ) • (Y + Yᴴ)) := by
      rw [conjTranspose_smul, hBs, Complex.star_def, Complex.conj_I, neg_smul]
    have hAV := hskew _ hA hAs
    have hBV : (1 / 2 : ℝ) • (Y + Yᴴ) ∈ lieSubmodule V hVc := by
      have h := Submodule.neg_mem _ (smul_I_mem_lieSubmodule V hVpoly hVc _ (hskew _ hIB hIBs))
      rwa [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h
    have e : (1 / 2 : ℝ) • (Y - Yᴴ) + (1 / 2 : ℝ) • (Y + Yᴴ) = Y := by
      rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ Y, smul_smul]
      norm_num
    rw [← e]
    exact Submodule.add_mem _ hAV hBV
  -- The identity component of `Z` lies in `V`: it is generated by exponentials.
  have hZ0V : identityComponent Z ≤ V := by
    rintro _ ⟨z, hz, rfl⟩
    have E := isExpLieAlgebra_of_isClosed Z hZc
    rw [← E.closure_range_expG] at hz
    induction hz using Subgroup.closure_induction'' with
    | mem x hx =>
      obtain ⟨Y, rfl⟩ := hx
      have h := hlie Y Y.2 1
      rw [one_smul] at h
      exact h
    | inv_mem x hx =>
      obtain ⟨Y, rfl⟩ := hx
      have h := hlie Y Y.2 1
      rw [one_smul] at h
      exact V.inv_mem h
    | one => exact V.one_mem
    | mul x y _ _ hx hy => exact V.mul_mem hx hy
  -- Conversely, polar decomposition: `g = u q` with `q ∈ Z°` positive and `u ∈ V ∩ U(n)`;
  -- the unitary Chevalley theorem puts `u` into `K°`.
  have hVZ0 : V ≤ identityComponent Z := by
    intro g hg
    have hgZ : g ∈ Z := hVZ hg
    set P := star g * g with hPdef
    have hP : P.val.PosDef := posDef_star_mul_self g
    have hPZ : P ∈ Z := Z.mul_mem (hZs g hgZ) hgZ
    set q := expUnit 𝕄 ((1 / 2 : ℝ) • posLog P hP) with hqdef
    have hqZ0 : q ∈ identityComponent Z :=
      expUnit_smul_mem_identityComponent (fun t => posLog_mem_lieSubmodule hZ hZc hP hPZ t) _
    have hqP : q = positivePower P hP (1 / 2) := by rw [hqdef, expUnit_smul_posLog]
    have hq : q.val.PosDef := by rw [hqP]; exact positivePower_posDef P hP _
    have hqstar : star q = q := star_eq_self_of_posDef hq
    have hqq : q * q = P := by rw [hqP]; exact positivePower_half_sq P hP
    have hu : g * q⁻¹ ∈ unitaryUnits n := by
      rw [mem_unitaryUnits, mem_unitaryGroup_iff']
      have h : star (g * q⁻¹) * (g * q⁻¹) = 1 := by
        rw [star_mul, star_inv, hqstar]
        calc q⁻¹ * star g * (g * q⁻¹) = q⁻¹ * (star g * g) * q⁻¹ := by simp only [mul_assoc]
          _ = 1 := by rw [← hPdef, ← hqq]; group
      have h' := congrArg Units.val h
      rwa [Units.val_mul, Units.coe_star, Units.val_one] at h'
    have huV : g * q⁻¹ ∈ V := V.mul_mem hg (V.inv_mem (hZ0V hqZ0))
    have huK0 : g * q⁻¹ ∈ K0 := by
      by_contra h
      obtain ⟨p, hp0, hp1⟩ := UnitaryChevalley.exists_polynomial_separating K0 hK0
        (hK0K.trans inf_le_right) hu h
      exact hp1 (huV p hp0)
    have h := (identityComponent Z).mul_mem (identityComponent_mono inf_le_left huK0) hqZ0
    rwa [inv_mul_cancel_right] at h
  exact le_antisymm hZ0V hVZ0

/-- The identity component of a polynomially defined subgroup of `GL_n(ℂ)` stable under conjugate
transpose is polynomially defined. -/
theorem isPolynomiallyDefined_identityComponent (Z : Subgroup (GL (Fin n) ℂ))
    (hZ : IsPolynomiallyDefined Z) (hZs : ∀ g ∈ Z, star g ∈ Z) :
    IsPolynomiallyDefined (identityComponent Z) := by
  rw [identityComponent_eq_zariskiClosure Z hZ hZs]
  exact isPolynomiallyDefined_zariskiClosure _

end IdentityComponent

end Langlands.Group.SelfAdjointIdentityComponent
