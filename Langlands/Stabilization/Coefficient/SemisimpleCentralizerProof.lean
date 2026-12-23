import Langlands.Stabilization.Coefficient.SemisimpleCentralizer
import Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof
import Langlands.Stabilization.Elliptic.DualModel.Unipotent
import Langlands.Group.SelfAdjointIdentityComponent

/-! # Proof of the semisimple centralizer statement -/

noncomputable section

set_option autoImplicit false

open Matrix MvPolynomial NormedSpace Langlands.LinearLieGroup
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
open Langlands.Group.CompactMatrixZariski Langlands.Group.SelfAdjointIdentityComponent
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.OutKernel
open Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Elliptic

namespace Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof

section Polynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Evaluation at a conjugate `x⁻¹ g x` is evaluation of another polynomial at `g`. -/
theorem exists_eval_conj (x : GL ι ℂ) (p : MvPolynomial (Coordinate ι) ℂ) :
    ∃ q : MvPolynomial (Coordinate ι) ℂ, ∀ g : GL ι ℂ,
      eval (values g) q = eval (values (x⁻¹ * g * x)) p := by
  obtain ⟨q, hq⟩ := exists_eval_mul_right x p
  exact ⟨leftTranslate x⁻¹ q, fun g => by rw [eval_leftTranslate, hq]⟩

/-- A conjugate of a polynomially defined subgroup is polynomially defined. -/
theorem isPolynomiallyDefined_of_conj {A B : Subgroup (GL ι ℂ)} (hA : IsPolynomiallyDefined A)
    (x : GL ι ℂ) (hB : ∀ g, g ∈ B ↔ x⁻¹ * g * x ∈ A) : IsPolynomiallyDefined B := by
  obtain ⟨S, hS⟩ := hA
  refine ⟨{q | ∃ p ∈ S, ∀ g : GL ι ℂ, eval (values g) q = eval (values (x⁻¹ * g * x)) p},
    fun g => ?_⟩
  rw [hB, hS]
  constructor
  · rintro h q ⟨p, hp, hq⟩
    rw [hq]
    exact h p hp
  · intro h p hp
    obtain ⟨q, hq⟩ := exists_eval_conj x p
    rw [← hq]
    exact h q ⟨p, hp, hq⟩

/-- The determinant as a polynomial in the matrix entries. -/
def detPoly : MvPolynomial (ι × ι) ℂ := (mvPolynomialX ι ι ℂ).det

/-- An entry of the adjugate as a polynomial in the matrix entries. -/
def adjPoly (i j : ι) : MvPolynomial (ι × ι) ℂ := (mvPolynomialX ι ι ℂ).adjugate i j

theorem eval_detPoly (M : Matrix ι ι ℂ) : eval (fun ij => M ij.1 ij.2) detPoly = M.det := by
  rw [detPoly, RingHom.map_det, mvPolynomialX_mapMatrix_eval]

theorem eval_adjPoly (M : Matrix ι ι ℂ) (i j : ι) :
    eval (fun ij => M ij.1 ij.2) (adjPoly i j) = M.adjugate i j := by
  change ((eval fun ij : ι × ι => M ij.1 ij.2).mapMatrix (mvPolynomialX ι ι ℂ).adjugate) i j = _
  rw [RingHom.map_adjugate, mvPolynomialX_mapMatrix_eval]

theorem adjugate_apply_eq (g : GL ι ℂ) (i j : ι) :
    (g : Matrix ι ι ℂ).adjugate i j = (g : Matrix ι ι ℂ).det * (g⁻¹ : GL ι ℂ) i j := by
  have h : (g : Matrix ι ι ℂ).adjugate =
      (g : Matrix ι ι ℂ).det • ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) := by
    calc (g : Matrix ι ι ℂ).adjugate
        = ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) * ((g : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ).adjugate) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = (g : Matrix ι ι ℂ).det • ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) := by
          rw [mul_adjugate, mul_smul_comm, mul_one]
  rw [h, Matrix.smul_apply, smul_eq_mul]

/-- A polynomial in the entries and the inverse entries, multiplied by a power of the
determinant, is a polynomial in the entries alone. -/
theorem exists_entry_polynomial (p : MvPolynomial (Coordinate ι) ℂ) :
    ∃ (N : ℕ) (q : MvPolynomial (ι × ι) ℂ), ∀ g : GL ι ℂ,
      eval (fun ij => (g : Matrix ι ι ℂ) ij.1 ij.2) q =
        (g : Matrix ι ι ℂ).det ^ N * eval (values g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun g => by rw [eval_C, eval_C, pow_zero, one_mul]⟩
  | add p q hp hq =>
    obtain ⟨N₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, q₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, q₁ * detPoly ^ N₂ + q₂ * detPoly ^ N₁, fun g => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h₁, h₂, eval_detPoly, map_add]
    ring
  | mul_X p c hp =>
    obtain ⟨N, q, h⟩ := hp
    cases c with
    | entry i j =>
      refine ⟨N, q * X (i, j), fun g => ?_⟩
      rw [map_mul, map_mul, h, eval_X, eval_X]
      rw [mul_assoc]
      rfl
    | inverseEntry i j =>
      refine ⟨N + 1, q * adjPoly i j, fun g => ?_⟩
      rw [map_mul, map_mul, h, eval_adjPoly, eval_X, adjugate_apply_eq]
      change _ = _ * (_ * (g⁻¹ : GL ι ℂ) i j)
      ring

end Polynomial

/-- A polynomially defined subgroup is Zariski closed in the sense of
`StandardModel.Algebraic`. -/
theorem algebraic_of_isPolynomiallyDefined {n : ℕ} {C : Subgroup (ComplexGL n)}
    (hC : IsPolynomiallyDefined C) : StandardModel.Algebraic C := by
  obtain ⟨S, hS⟩ := hC
  intro x hx
  rw [hS]
  intro p hp
  obtain ⟨N, q, hq⟩ := exists_entry_polynomial p
  have h := hx q fun y hy => by rw [hq, (hS y).mp hy p hp, mul_zero]
  rw [hq] at h
  exact (mul_eq_zero.mp h).resolve_left
    (pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero)

/-- A subgroup that is Zariski closed in the sense of `StandardModel.Algebraic` is polynomially
defined. -/
theorem isPolynomiallyDefined_of_algebraic {n : ℕ} {H : Subgroup (ComplexGL n)}
    (hH : StandardModel.Algebraic H) : IsPolynomiallyDefined H := by
  classical
  let f : Fin n × Fin n → Coordinate (Fin n) := fun ij => Coordinate.entry ij.1 ij.2
  have key : ∀ (x : ComplexGL n) (p : MvPolynomial (Fin n × Fin n) ℂ),
      eval (values x) (rename f p) = eval (fun ij => x.val ij.1 ij.2) p := by
    intro x p
    rw [eval_rename]
    rfl
  refine ⟨{q | ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      (∀ y ∈ H, eval (fun ij => y.val ij.1 ij.2) p = 0) ∧ q = rename f p}, fun g => ⟨?_, ?_⟩⟩
  · rintro hg q ⟨p, hp, rfl⟩
    rw [key]
    exact hp g hg
  · intro h
    exact hH g fun p hp => by
      rw [← key]
      exact h _ ⟨p, hp, rfl⟩

/-- A subgroup of `GL_m(ℂ)` stable under conjugate transpose has stable complements: the
orthogonal complement of a stable subspace for the standard Hermitian form is stable. -/
theorem hasStableComplements_of_star_mem {m : ℕ} (G : Subgroup (GL (Fin m) ℂ))
    (hG : ∀ g ∈ G, star g ∈ G) : DualModelConstruction.HasStableComplements G := by
  intro W hW
  let e : EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] (Fin m → ℂ) := WithLp.linearEquiv 2 ℂ (Fin m → ℂ)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
    W.comap (e : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (Fin m → ℂ))
  have hKW : K.map (e : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (Fin m → ℂ)) = W :=
    Submodule.map_comap_eq_of_surjective (f := (e : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (Fin m → ℂ)))
      e.surjective W
  refine ⟨Kᗮ.map (e : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (Fin m → ℂ)), ?_, ?_⟩
  · have h := (Submodule.orderIsoMapComap e).isCompl_iff.mp
      K.isCompl_orthogonal
    change IsCompl (K.map (e : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (Fin m → ℂ)))
      (Kᗮ.map (e : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (Fin m → ℂ))) at h
    rwa [hKW] at h
  · intro h hh w hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨e.symm ((h : Matrix (Fin m) (Fin m) ℂ) *ᵥ e v), ?_, e.apply_symm_apply _⟩
    simp only [SetLike.mem_coe] at hv ⊢
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have hu' : e.symm (((star h : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ e u) ∈ K := by
      show e (e.symm _) ∈ W
      rw [e.apply_symm_apply]
      exact hW _ (hG h hh) _ hu
    have h0 := hv _ hu'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0 ⊢
    change e v ⬝ᵥ star (((star h : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ e u) = 0 at h0
    change ((h : Matrix (Fin m) (Fin m) ℂ) *ᵥ e v) ⬝ᵥ star (e u) = 0
    rw [← h0]
    calc ((h : Matrix (Fin m) (Fin m) ℂ) *ᵥ e v) ⬝ᵥ star (e u)
        = star (e u) ⬝ᵥ ((h : Matrix (Fin m) (Fin m) ℂ) *ᵥ e v) := dotProduct_comm _ _
      _ = (star (e u) ᵥ* (h : Matrix (Fin m) (Fin m) ℂ)) ⬝ᵥ e v := dotProduct_mulVec _ _ _
      _ = e v ⬝ᵥ (star (e u) ᵥ* (h : Matrix (Fin m) (Fin m) ℂ)) := dotProduct_comm _ _
      _ = e v ⬝ᵥ star (((star h : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ e u) := by
        rw [Units.coe_star, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The identity component of a subgroup stable under conjugate transpose is stable under
conjugate transpose. -/
theorem star_mem_identityComponent {n : ℕ} {Z : Subgroup (GL (Fin n) ℂ)}
    (hZs : ∀ g ∈ Z, star g ∈ Z) {g : GL (Fin n) ℂ} (hg : g ∈ identityComponent Z) :
    star g ∈ identityComponent Z := by
  obtain ⟨z, hz, rfl⟩ := hg
  let φ : Z → Z := fun x => ⟨star (x : GL (Fin n) ℂ), hZs x x.2⟩
  have hφ : Continuous φ := (continuous_star.comp continuous_subtype_val).subtype_mk _
  have hφ1 : φ 1 = 1 := Subtype.ext (star_one _)
  have h' := hφ.image_connectedComponent_subset (1 : Z) ⟨z, hz, rfl⟩
  rw [hφ1] at h'
  exact Subgroup.mem_map.mpr ⟨φ z, h', rfl⟩

/-- **The identity component of the centralizer of a semisimple element.** -/
theorem semisimpleCentralizer : SemisimpleCentralizerStatement := by
  intro n H hAlg hconn hunip s hsH hs C hC
  have hHP : IsPolynomiallyDefined H := isPolynomiallyDefined_of_algebraic hAlg
  have hHc : IsClosed (H : Set (ComplexGL n)) := Langlands.Group.Mostow.isClosed_of_isPolynomiallyDefined H hHP
  have hHi : ∀ X ∈ lieSubmodule H hHc, Complex.I • X ∈ lieSubmodule H hHc :=
    fun X hX => smul_I_mem_lieSubmodule H hHP hHc X hX
  have hsG : ∀ g ∈ H, s * g * s⁻¹ ∈ H := fun g hg =>
    H.mul_mem (H.mul_mem hsH hg) (H.inv_mem hsH)
  -- Step A: a finite-order replacement `d₀` of `s` with the same commutant, normalizing `H`.
  obtain ⟨d₀, m, hm, hdm, ⟨N, a', hd₀⟩, hcomm₀⟩ := exists_finiteOrder_replacement hs
  have hsL : ∀ X ∈ lieSubmodule H hHc, conjLin s X ∈ lieSubmodule H hHc :=
    fun X hX => conjLin_mem_lieSubmodule hHc hsG hX
  have hd₀L : ∀ X ∈ lieSubmodule H hHc, conjLin d₀ X ∈ lieSubmodule H hHc :=
    fun X hX => conjLin_mem_of_sum hHi hsL hd₀ hX
  have hd₀G : ∀ g ∈ H, d₀ * g * d₀⁻¹ ∈ H := fun g hg =>
    conj_mem_of_conjLin_mem hHc hconn hd₀L hg
  have hsum : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      Commute X (s : Matrix (Fin n) (Fin n) ℂ) →
        conjLin d₀ X = (∑ k ∈ Finset.range N, a' k) • X := by
    intro X hX
    rw [hd₀, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [OutFiniteTorus.conjLin_eq_of_commute'
      (by rw [Units.val_pow_eq_pow_val]; exact hX.pow_right k)]
  have h1 := hsum 1 (Commute.one_left _)
  rw [conjLin_apply, mul_one, Units.mul_inv] at h1
  have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      Commute X (d₀ : Matrix (Fin n) (Fin n) ℂ) ↔
        Commute X (s : Matrix (Fin n) (Fin n) ℂ) := by
    intro X
    refine ⟨hcomm₀ X, fun hX => OutFiniteTorus.commute_of_conjLin_eq ?_⟩
    calc conjLin d₀ X = (∑ k ∈ Finset.range N, a' k) • X := hsum X hX
      _ = ((∑ k ∈ Finset.range N, a' k) • (1 : Matrix (Fin n) (Fin n) ℂ)) * X := by
        rw [smul_mul_assoc, one_mul]
      _ = X := by rw [← h1, one_mul]
  -- Step B: Mostow's theorem gives a conjugate `G₁ = x₀ H x₀⁻¹` stable under conjugate
  -- transpose.
  obtain ⟨x₀, hx₀⟩ := Langlands.Group.Mostow.exists_conj_star_mem H hHP hconn hunip
  let G₁ : Subgroup (ComplexGL n) := H.comap (MulAut.conj x₀⁻¹).toMonoidHom
  have hmem1 : ∀ g, g ∈ G₁ ↔ x₀⁻¹ * g * x₀ ∈ H := fun g => by
    simp only [G₁, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  have hGs₁ : ∀ g ∈ G₁, star g ∈ G₁ := fun g hg => (hmem1 _).2 (hx₀ g ((hmem1 g).1 hg))
  have hGP₁ : IsPolynomiallyDefined G₁ := isPolynomiallyDefined_of_conj hHP x₀ hmem1
  have hGc₁ : IsClosed (G₁ : Set (ComplexGL n)) :=
    Langlands.Group.Mostow.isClosed_of_isPolynomiallyDefined G₁ hGP₁
  -- Step C: conjugate `d₁ = x₀ d₀ x₀⁻¹` into the unitary group by `b` normalizing `G₁`.
  set d₁ := x₀ * d₀ * x₀⁻¹ with hd₁_def
  have hd₁G : ∀ g ∈ G₁, d₁ * g * d₁⁻¹ ∈ G₁ := by
    intro g hg
    rw [hmem1] at hg ⊢
    have e : x₀⁻¹ * (d₁ * g * d₁⁻¹) * x₀ = d₀ * (x₀⁻¹ * g * x₀) * d₀⁻¹ := by
      simp only [hd₁_def]
      group
    rw [e]
    exact hd₀G _ hg
  have hdm₁ : d₁ ^ m = 1 := by rw [hd₁_def, conj_pow, hdm, mul_one, mul_inv_cancel]
  obtain ⟨b, hbG, hbG', hbu⟩ := exists_normalizer_conj_unitary G₁ hGc₁ hGP₁ hGs₁ hm hdm₁ hd₁G
  set c := b⁻¹ * x₀ with hc_def
  have hmemc : ∀ g, g ∈ G₁ ↔ c⁻¹ * g * c ∈ H := by
    intro g
    have e : c⁻¹ * g * c = x₀⁻¹ * (b * g * b⁻¹) * x₀ := by simp only [hc_def]; group
    rw [e, ← hmem1]
    constructor
    · exact hbG g
    · intro h
      have h2 := hbG' _ h
      have e2 : b⁻¹ * (b * g * b⁻¹) * b = g := by group
      rwa [e2] at h2
  set d := b⁻¹ * d₁ * b with hd_def
  have hdc : d = c * d₀ * c⁻¹ := by simp only [hd_def, hd₁_def, hc_def]; group
  set s₂ := c * s * c⁻¹ with hs₂_def
  have hcomm₂ : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      Commute X (s₂ : Matrix (Fin n) (Fin n) ℂ) ↔ Commute X (d : Matrix (Fin n) (Fin n) ℂ) := by
    intro X
    rw [hs₂_def, hdc, UntwistedOutFiniteProof.commute_conj_iff,
      UntwistedOutFiniteProof.commute_conj_iff, hcomm]
  -- The centralizer `Z` of `s₂` in `G₁`; it is the conjugate by `c` of the centralizer of `s`
  -- in `H`, and it is stable under conjugate transpose since `d` is unitary.
  let Z : Subgroup (ComplexGL n) := G₁ ⊓ Subgroup.centralizer {s₂}
  have hmemZ : ∀ y, y ∈ Z ↔ c⁻¹ * y * c ∈ H ∧ s * (c⁻¹ * y * c) = c⁻¹ * y * c * s := by
    intro y
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, hmemc, hs₂_def,
      UntwistedOutFiniteProof.conj_comm_iff]
  have hZs : ∀ g ∈ Z, star g ∈ Z := by
    intro g hg
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    refine ⟨hGs₁ g hg.1, Units.ext ?_⟩
    have hgd : Commute (g : Matrix (Fin n) (Fin n) ℂ) (d : Matrix (Fin n) (Fin n) ℂ) :=
      (hcomm₂ _).mp (congrArg Units.val hg.2)
    have h1 : Commute (g : Matrix (Fin n) (Fin n) ℂ)ᴴ (d : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      have := hgd.star_star
      rwa [star_eq_conjTranspose, star_eq_conjTranspose] at this
    rw [← coe_inv_of_mem_unitaryUnits (mem_unitaryUnits.2 hbu)] at h1
    have h3 := (hcomm₂ _).mpr (Commute.units_inv_right_iff.mp h1)
    rw [Units.val_mul, Units.val_mul, Units.coe_star, star_eq_conjTranspose]
    exact h3.eq
  have hZP : IsPolynomiallyDefined Z :=
    OutFiniteTorus.isPolynomiallyDefined_inf hGP₁ (isPolynomiallyDefined_centralizer {s₂})
  have hG'P := isPolynomiallyDefined_identityComponent Z hZP hZs
  -- `C` is the conjugate by `c⁻¹` of the identity component of `Z`.
  let φ : ComplexGL n ≃ₜ ComplexGL n := (Homeomorph.mulLeft c).trans (Homeomorph.mulRight c⁻¹)
  have hφ : ∀ g, φ g = c * g * c⁻¹ := fun g => rfl
  have hF1 : (1 : ComplexGL n) ∈ {g : ComplexGL n | g ∈ H ∧ s * g = g * s} :=
    ⟨H.one_mem, by rw [mul_one, one_mul]⟩
  have hφF : φ '' {g : ComplexGL n | g ∈ H ∧ s * g = g * s} = (Z : Set (ComplexGL n)) := by
    ext y
    rw [SetLike.mem_coe, hmemZ]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [hφ]
      have e : c⁻¹ * (c * g * c⁻¹) * c = g := by group
      rw [e]
      exact hg
    · intro hy
      refine ⟨c⁻¹ * y * c, hy, ?_⟩
      rw [hφ]
      group
  have hφ1 : φ 1 = 1 := by rw [hφ, mul_one, mul_inv_cancel]
  have hkey : φ '' (C : Set (ComplexGL n)) = (identityComponent Z : Set (ComplexGL n)) := by
    rw [hC, φ.image_connectedComponentIn hF1, hφF, hφ1, coe_identityComponent,
      connectedComponentIn_eq_image Z.one_mem]
    rfl
  have hCmem : ∀ g, g ∈ C ↔ c * g * c⁻¹ ∈ identityComponent Z := by
    intro g
    show g ∈ (C : Set (ComplexGL n)) ↔ φ g ∈ (identityComponent Z : Set (ComplexGL n))
    rw [← hkey]
    exact φ.injective.mem_set_image.symm
  refine ⟨algebraic_of_isPolynomiallyDefined (isPolynomiallyDefined_of_conj hG'P c⁻¹
    fun g => by rw [hCmem, inv_inv]), ?_⟩
  -- No nontrivial normal unipotent subgroup: transport to the identity component of `Z`.
  intro M hM hu
  let M' : Subgroup (ComplexGL n) := (M.map C.subtype).map (MulAut.conj c).toMonoidHom
  have hM'G : M' ≤ identityComponent Z := by
    rintro _ ⟨_, ⟨g, -, rfl⟩, rfl⟩
    exact (hCmem g).mp g.2
  have hnorm : ∀ h ∈ identityComponent Z, ∀ y ∈ M', h * y * h⁻¹ ∈ M' := by
    rintro h hh _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hk : c⁻¹ * h * c ∈ C := by
      rw [hCmem]
      have e : c * (c⁻¹ * h * c) * c⁻¹ = h := by group
      rw [e]
      exact hh
    let k : C := ⟨c⁻¹ * h * c, hk⟩
    refine ⟨((k * g * k⁻¹ : C) : ComplexGL n), ⟨k * g * k⁻¹, hM.conj_mem g hg k, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype,
      Subgroup.coe_mul, Subgroup.coe_inv, k]
    group
  have hu' : ∀ y ∈ M', IsNilpotent ((y : Matrix (Fin n) (Fin n) ℂ) - 1) := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := hu g hg
    refine ⟨k, ?_⟩
    have e : (((MulAut.conj c).toMonoidHom (C.subtype g) : ComplexGL n) :
        Matrix (Fin n) (Fin n) ℂ) - 1 =
        (c : Matrix (Fin n) (Fin n) ℂ) * (g.val.val - 1) * ((c⁻¹ : ComplexGL n) :
          Matrix (Fin n) (Fin n) ℂ) := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype,
        Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e, Units.conj_pow, hk, mul_zero, zero_mul]
  have h := DualModelConstruction.eq_one_of_unipotent_normalized (identityComponent Z)
    (hasStableComplements_of_star_mem _ fun g hg => star_mem_identityComponent hZs hg)
    M' hM'G hnorm hu'
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  apply Subtype.ext
  have hg1 := h _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype] at hg1
  have e : (g : ComplexGL n) = c⁻¹ * (c * g * c⁻¹) * c := by group
  rw [e, hg1, Subgroup.coe_one, mul_one, inv_mul_cancel]

end Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof
