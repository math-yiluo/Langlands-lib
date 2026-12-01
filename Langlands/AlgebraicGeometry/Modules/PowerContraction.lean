import Langlands.AlgebraicGeometry.Modules.BiCech.Cup
import Langlands.AlgebraicGeometry.Modules.TensorContractionSections
import Langlands.AlgebraicGeometry.ModuleLinear

/-!
# Contraction of tensor powers by maps to the structure sheaf

For a module sheaf `P` on a scheme `X` and a morphism `g : Pᵃ ⟶ 𝒪_X` (where `Pⁿ` is the
right-associated tensor power `tensorPow P n`), `contract g k : P^(a + k) ⟶ Pᵏ` applies `g`
to the innermost `a` factors. When `P = L⁻¹` for a line bundle `L`, such a `g` plays the role
of a section of `Lᵃ` and `contract g k` is multiplication by it.

Everything is computed on local frames: if `e` is a section of `P` over `W`, its tensor
powers `powSection e n` (`e⁰ = 1`, `e^(n+1) = e ⊗ eⁿ`) are frames when `e` is, and
`contract g k` sends `e^(a+k)` to `g(eᵃ) • eᵏ` (`contract_app_powSection`). Two morphisms
out of a module sheaf agreeing on local frames around every point agree
(`hom_ext_of_isFrameOn`). This gives commutation of contractions by two maps
(`contractTo_comm`) and their linearity in `g` (`contractTo_sub_smul`) without any monoidal
coherence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.BiCech

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Modules.PowerContraction

variable {X : Scheme.{u}} {P : X.Modules}

/-- The tensor powers of a local section: `e⁰ = 1` and `e^(n+1) = e ⊗ eⁿ`. -/
def powSection {W : X.Opens} (e : Γ(P, W)) : (n : ℕ) → Γ(tensorPow P n, W)
  | 0 => (1 : Γ(X, W))
  | n + 1 => tsec (A := P) (B := tensorPow P n) e (powSection e n)

lemma powSection_zero {W : X.Opens} (e : Γ(P, W)) :
    powSection e 0 = (show Γ(tensorPow P 0, W) from (1 : Γ(X, W))) := rfl

lemma powSection_succ {W : X.Opens} (e : Γ(P, W)) (n : ℕ) :
    powSection e (n + 1) = tsec (A := P) (B := tensorPow P n) e (powSection e n) := rfl

/-- Tensor powers of sections commute with restriction. -/
lemma powSection_restrict {W W' : X.Opens} (h : W' ≤ W) (e : Γ(P, W)) (n : ℕ) :
    (tensorPow P n).presheaf.map (homOfLE h).op (powSection e n) =
      powSection (P.presheaf.map (homOfLE h).op e) n := by
  induction n with
  | zero => exact (X.presheaf.map (homOfLE h).op).hom.map_one
  | succ n ih =>
    rw [powSection_succ, powSection_succ, ← ih]
    exact tsec_map h e (powSection e n)

/-- `(c • e)ⁿ = cⁿ • eⁿ`. -/
lemma powSection_smul {W : X.Opens} (c : Γ(X, W)) (e : Γ(P, W)) (n : ℕ) :
    powSection (c • e) n = c ^ n • powSection e n := by
  induction n with
  | zero =>
    change (1 : Γ(X, W)) = c ^ 0 • (1 : Γ(X, W))
    rw [pow_zero, one_smul]
  | succ n ih =>
    rw [powSection_succ, powSection_succ, ih, tsec_smul, tsec_smul_right, smul_smul, pow_succ']

/-- The section `1` of the structure sheaf is a frame. -/
lemma isFrameOn_one (W V : X.Opens) :
    Scheme.Modules.IsFrameOn (M := tensorPow P 0) (show Γ(tensorPow P 0, W) from (1 : Γ(X, W)))
      V := by
  intro W' hW' _
  have e : (tensorPow P 0).presheaf.map (homOfLE hW').op
      (show Γ(tensorPow P 0, W) from (1 : Γ(X, W))) = (1 : Γ(X, W')) :=
    (X.presheaf.map (homOfLE hW').op).hom.map_one
  simp only [e]
  refine ⟨fun g g' hg => ?_, fun y => ⟨y, ?_⟩⟩
  · have h1 : g * 1 = g' * 1 := hg
    simpa using h1
  · exact mul_one (show Γ(X, W') from y)

/-- Tensor powers of a frame are frames. -/
lemma isFrameOn_powSection {W : X.Opens} {e : Γ(P, W)} (he : Scheme.Modules.IsFrameOn e W)
    (n : ℕ) : Scheme.Modules.IsFrameOn (powSection e n) W := by
  induction n with
  | zero => exact isFrameOn_one W W
  | succ n ih => exact isFrameOn_tsec he ih

/-- Transport of tensor powers along an equality of exponents. -/
lemma eqToHom_app_powSection {W : X.Opens} (e : Γ(P, W)) {n m : ℕ} (h : n = m) :
    (eqToHom (congrArg (tensorPow P) h)).app W (powSection e n) = powSection e m := by
  subst h
  rfl

/-- Contraction of the innermost `a` factors of `P^(a + k)` by `g : Pᵃ ⟶ 𝒪_X`. -/
def contract {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) :
    (k : ℕ) → (tensorPow P (a + k) ⟶ tensorPow P k)
  | 0 => g
  | k + 1 => tensorMap (𝟙 P) (contract g k)

/-- The coefficient `g(eᵃ)` of `g : Pᵃ ⟶ 𝒪_X` on a local section `e` of `P`. -/
abbrev coeff {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) {W : X.Opens} (e : Γ(P, W)) :
    Γ(X, W) :=
  g.app W (powSection e a)

/-- `contract g k` sends `e^(a+k)` to `g(eᵃ) • eᵏ`. -/
lemma contract_app_powSection {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) {W : X.Opens}
    (e : Γ(P, W)) (k : ℕ) :
    (contract g k).app W (powSection e (a + k)) = coeff g e • powSection e k := by
  induction k with
  | zero => exact (mul_one (coeff g e)).symm
  | succ k ih =>
    change (tensorMap (𝟙 P) (contract g k)).app W
      (pureSection P (tensorPow P (a + k)) W e (powSection e (a + k))) = _
    rw [tensorMap_pureSection, ih]
    exact tsec_smul_right _ _ _

/-- Contraction from `Pⁿ` to `Pᵐ` for `n = a + m`. -/
def contractTo {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) (n m : ℕ) (h : n = a + m) :
    tensorPow P n ⟶ tensorPow P m :=
  eqToHom (congrArg (tensorPow P) h) ≫ contract g m

lemma contractTo_app_powSection {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) (n m : ℕ)
    (h : n = a + m) {W : X.Opens} (e : Γ(P, W)) :
    (contractTo g n m h).app W (powSection e n) = coeff g e • powSection e m := by
  change (contract g m).app W ((eqToHom (congrArg (tensorPow P) h)).app W (powSection e n)) = _
  rw [eqToHom_app_powSection e h, contract_app_powSection]

/-- Two morphisms out of `M` agree if they agree on frames of `M` around every point. -/
lemma hom_ext_of_isFrameOn {M N : X.Modules} (φ ψ : M ⟶ N)
    (h : ∀ x : X, ∃ (W : X.Opens) (e : Γ(M, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W ∧
      φ.app W e = ψ.app W e) : φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext m
  choose W e hxW he hφψ using h
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩
    (fun x : V => V ⊓ W x.1) V (fun _ => homOfLE inf_le_left) ?_ _ _ fun x => ?_
  · intro x hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hxW x⟩
  · obtain ⟨c, hc⟩ := (he x.1 (inf_le_right : V ⊓ W x.1 ≤ W x.1) inf_le_right).2
      (M.presheaf.map (homOfLE (inf_le_left : V ⊓ W x.1 ≤ V)).op m)
    change N.presheaf.map _ (φ.app V m) = N.presheaf.map _ (ψ.app V m)
    have nφ := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality
      (homOfLE (inf_le_left : V ⊓ W x.1 ≤ V)).op) m
    have nψ := ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality
      (homOfLE (inf_le_left : V ⊓ W x.1 ≤ V)).op) m
    have nφ' := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality
      (homOfLE (inf_le_right : V ⊓ W x.1 ≤ W x.1)).op) (e x.1)
    have nψ' := ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality
      (homOfLE (inf_le_right : V ⊓ W x.1 ≤ W x.1)).op) (e x.1)
    simp only [ConcreteCategory.comp_apply,
      Scheme.Modules.mapPresheaf_app] at nφ nψ nφ' nψ'
    change φ.app _ (M.presheaf.map _ m) = N.presheaf.map _ (φ.app V m) at nφ
    change ψ.app _ (M.presheaf.map _ m) = N.presheaf.map _ (ψ.app V m) at nψ
    change φ.app _ (M.presheaf.map _ (e x.1)) = N.presheaf.map _ (φ.app _ (e x.1)) at nφ'
    change ψ.app _ (M.presheaf.map _ (e x.1)) = N.presheaf.map _ (ψ.app _ (e x.1)) at nψ'
    rw [← nφ, ← nψ, ← hc, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, nφ', nψ',
      hφψ x.1]

/-- Contractions by two maps commute. -/
lemma contractTo_comm (hP : ∀ x : X, ∃ (W : X.Opens) (e : Γ(P, W)), x ∈ W ∧
      Scheme.Modules.IsFrameOn e W)
    {a b : ℕ} (g : tensorPow P a ⟶ structureSheaf X) (g' : tensorPow P b ⟶ structureSheaf X)
    (n m m' p : ℕ) (h₁ : n = a + m) (h₂ : m = b + p) (h₃ : n = b + m') (h₄ : m' = a + p) :
    contractTo g n m h₁ ≫ contractTo g' m p h₂ = contractTo g' n m' h₃ ≫ contractTo g m' p h₄ := by
  refine hom_ext_of_isFrameOn _ _ fun x => ?_
  obtain ⟨W, e, hxW, he⟩ := hP x
  refine ⟨W, powSection e n, hxW, isFrameOn_powSection he n, ?_⟩
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  change (contractTo g' m p h₂).app W ((contractTo g n m h₁).app W (powSection e n)) =
    (contractTo g m' p h₄).app W ((contractTo g' n m' h₃).app W (powSection e n))
  rw [contractTo_app_powSection, contractTo_app_powSection, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.Hom.app_smul, contractTo_app_powSection, contractTo_app_powSection,
    smul_smul, smul_smul, mul_comm]

/-- Contraction is linear in the contracting map. -/
lemma contractTo_sub_smul (hP : ∀ x : X, ∃ (W : X.Opens) (e : Γ(P, W)), x ∈ W ∧
      Scheme.Modules.IsFrameOn e W)
    {a : ℕ} (g g' : tensorPow P a ⟶ structureSheaf X) (r : Γ(X, ⊤)) (n m : ℕ) (h : n = a + m) :
    contractTo (g - scalarHom r g') n m h = contractTo g n m h - scalarHom r (contractTo g' n m h) := by
  refine hom_ext_of_isFrameOn _ _ fun x => ?_
  obtain ⟨W, e, hxW, he⟩ := hP x
  refine ⟨W, powSection e n, hxW, isFrameOn_powSection he n, ?_⟩
  rw [contractTo_app_powSection, Scheme.Modules.Hom.sub_app]
  change _ = (contractTo g n m h).app W (powSection e n) -
    restrictScalar W r • (contractTo g' n m h).app W (powSection e n)
  rw [contractTo_app_powSection, contractTo_app_powSection, smul_smul, ← sub_smul]
  rfl

end Langlands.AlgebraicGeometry.Modules.PowerContraction
