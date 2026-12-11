import Langlands.Representation.RealReductive.AdjointCoefficientAlgebra
import Langlands.Representation.RealReductive.ParabolicCompactLevi

/-! # The nilradical coefficient determinant and the space of its translates -/

noncomputable section

open Module
open scoped Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### Products and left translates of functions -/

section Translate

variable {G : Type v} [Group G]

/-- Left translation `f ↦ f(g⁻¹ ·)` as an algebra endomorphism of the complex functions on a
group. -/
def funLeftTranslate (g : G) : (G → ℂ) →ₐ[ℂ] (G → ℂ) where
  toFun f x := f (g⁻¹ * x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem funLeftTranslate_apply (g : G) (f : G → ℂ) (x : G) :
    funLeftTranslate g f x = f (g⁻¹ * x) :=
  rfl

theorem funLeftTranslate_mul (g h : G) (f : G → ℂ) :
    funLeftTranslate g (funLeftTranslate h f) = funLeftTranslate (g * h) f :=
  funext fun x => by simp only [funLeftTranslate_apply, mul_inv_rev, mul_assoc]

theorem funLeftTranslate_one (f : G → ℂ) : funLeftTranslate (1 : G) f = f :=
  funext fun x => by simp only [funLeftTranslate_apply, inv_one, one_mul]

end Translate

/-- A product of `#s` members of a submodule `M` of a commutative algebra lies in `M ^ #s`. -/
theorem Submodule.prod_mem_pow_card {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (M : Submodule R A) {ι : Type*} (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, f i ∈ M) : ∏ i ∈ s, f i ∈ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

theorem adCoeff_sum_smul_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : ι → 𝔸) (b : 𝔸)
    (x : G) : R.adCoeff (∑ l ∈ s, c l • a l) b x = ∑ l ∈ s, (c l : ℂ) * R.adCoeff (a l) b x := by
  simp only [adCoeff_apply, map_sum, map_smul]
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, traceForm_zero_left, Complex.ofReal_zero]
  | cons l s hl ih =>
    rw [Finset.sum_cons, Finset.sum_cons, traceForm_add_left, Complex.ofReal_add, ih,
      traceForm_smul_left, Complex.ofReal_mul]

theorem adCoeff_sum_smul_right {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : 𝔸) (b : ι → 𝔸)
    (x : G) : R.adCoeff a (∑ l ∈ s, c l • b l) x = ∑ l ∈ s, (c l : ℂ) * R.adCoeff a (b l) x := by
  simp only [adCoeff_apply]
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty, Complex.ofReal_eq_zero]
    exact (traceForm_comm _ _).trans (traceForm_zero_left _)
  | cons l s hl ih =>
    rw [Finset.sum_cons, Finset.sum_cons, traceForm_add_right, Complex.ofReal_add, ih,
      traceForm_smul_right, Complex.ofReal_mul]

/-- Left translates of members of `adCoeffSpan` stay in `adCoeffSpan`. -/
theorem map_funLeftTranslate_adCoeffSpan_le (g : G) :
    R.adCoeffSpan.map (funLeftTranslate g).toLinearMap ≤ R.adCoeffSpan := by
  rw [adCoeffSpan, Submodule.map_span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have e : (funLeftTranslate g).toLinearMap (R.adCoeff a b) = R.adCoeff a (R.ad g b) :=
    funext fun x => R.adCoeff_inv_mul a b g x
  rw [e]
  exact R.adCoeff_mem_adCoeffSpan _ _

theorem funLeftTranslate_mem_adCoeffSpan_pow (g : G) (n : ℕ) {f : G → ℂ}
    (hf : f ∈ R.adCoeffSpan ^ n) : funLeftTranslate g f ∈ R.adCoeffSpan ^ n := by
  have h : (R.adCoeffSpan ^ n).map (funLeftTranslate g).toLinearMap ≤ R.adCoeffSpan ^ n := by
    rw [Submodule.map_pow]
    exact pow_le_pow_left' (R.map_funLeftTranslate_adCoeffSpan_le g) n
  exact h ⟨f, hf, rfl⟩

instance finiteDimensional_adCoeffSpan_pow (n : ℕ) :
    FiniteDimensional ℂ (R.adCoeffSpan ^ n : Submodule ℂ (G → ℂ)) := by
  have hfg : R.adCoeffSpan.FG := Module.Finite.iff_fg.mp inferInstance
  exact Module.Finite.iff_fg.mpr (hfg.pow n)

end RealReductiveGroup

/-! ### The nilradical coefficient determinant -/

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The chosen real basis `n₁, …, n_N` of the nilradical `𝔫`. -/
abbrev nilradicalBasis : Basis (Fin (finrank ℝ P.nilradical)) ℝ P.nilradical :=
  Module.finBasis ℝ P.nilradical

/-- The matrix of coefficients `B(Ad(x) nᵢ, nⱼ†)` of the adjoint action on the nilradical. -/
def nilradicalCoeffMatrix (x : G) :
    Matrix (Fin (finrank ℝ P.nilradical)) (Fin (finrank ℝ P.nilradical)) ℂ :=
  fun i j => R.adCoeff (P.nilradicalBasis i) (R.dagger (P.nilradicalBasis j)) x

/-- **The nilradical coefficient determinant** `φ(x) = det [B(Ad(x) nᵢ, nⱼ†)]`. -/
def nilradicalCoeffDet (x : G) : ℂ :=
  (P.nilradicalCoeffMatrix x).det

/-- The expansion of `Ad(s) nᵢ` in the basis `n`, for `s ∈ Z_G(A) N`. -/
theorem ad_nilradicalBasis (s : P.inducingSubgroup) (i : Fin (finrank ℝ P.nilradical)) :
    R.ad (s : G) (P.nilradicalBasis i) = ∑ l, LinearMap.toMatrix P.nilradicalBasis
      P.nilradicalBasis (P.nilradicalAd s) l i • (P.nilradicalBasis l : 𝔸) := by
  rw [← P.coe_nilradicalAd_apply]
  conv_lhs => rw [← P.nilradicalBasis.sum_repr (P.nilradicalAd s (P.nilradicalBasis i))]
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, LinearMap.toMatrix_apply]

/-- **Right covariance of the coefficient matrix**: `C(x s) = Aᵀ C(x)` with `A` the matrix of
`Ad(s)|𝔫`. -/
theorem nilradicalCoeffMatrix_mul (x : G) (s : P.inducingSubgroup) :
    P.nilradicalCoeffMatrix (x * s) = (Complex.ofRealHom.mapMatrix (LinearMap.toMatrix
      P.nilradicalBasis P.nilradicalBasis (P.nilradicalAd s)))ᵀ * P.nilradicalCoeffMatrix x := by
  ext i j
  have key : ∀ a b : 𝔸, R.adCoeff a b (x * s) = R.adCoeff (R.ad (s : G) a) b x := by
    intro a b
    simp only [RealReductiveGroup.adCoeff_apply, R.ad_mul]
  simp only [nilradicalCoeffMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  rw [key, P.ad_nilradicalBasis, R.adCoeff_sum_smul_left]

/-- **`φ(x s) = det(Ad(s)|𝔫) φ(x)`** for `s ∈ Z_G(A) N`. -/
theorem nilradicalCoeffDet_mul (x : G) (s : P.inducingSubgroup) :
    P.nilradicalCoeffDet (x * s) = (P.nilradicalDet s : ℂ) * P.nilradicalCoeffDet x := by
  rw [nilradicalCoeffDet, nilradicalCoeffMatrix_mul, Matrix.det_mul, Matrix.det_transpose,
    ← RingHom.map_det, LinearMap.det_toMatrix, Complex.ofRealHom_eq_coe, nilradicalDet_apply,
    nilradicalCoeffDet]

/-- **Left covariance of the coefficient matrix** under `m ∈ K ∩ Z_G(A) N`: `C(m⁻¹ x) = C(x) A`
with `A` the matrix of `Ad(m)|𝔫`. -/
theorem nilradicalCoeffMatrix_inv_mul (x : G) (m : P.inducingSubgroup)
    (hm : (m : G) ∈ R.maximalCompact) :
    P.nilradicalCoeffMatrix ((m : G)⁻¹ * x) = P.nilradicalCoeffMatrix x *
      Complex.ofRealHom.mapMatrix (LinearMap.toMatrix P.nilradicalBasis P.nilradicalBasis
        (P.nilradicalAd m)) := by
  ext i j
  simp only [nilradicalCoeffMatrix, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe]
  rw [R.adCoeff_inv_mul, R.ad_dagger_of_mem_maximalCompact hm, P.ad_nilradicalBasis]
  simp only [map_sum, map_smul]
  rw [R.adCoeff_sum_smul_right]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **`φ(m⁻¹ x) = φ(x) det(Ad(m)|𝔫)`** for `m ∈ K ∩ Z_G(A) N`. -/
theorem nilradicalCoeffDet_inv_mul (x : G) (m : P.inducingSubgroup)
    (hm : (m : G) ∈ R.maximalCompact) :
    P.nilradicalCoeffDet ((m : G)⁻¹ * x) = P.nilradicalCoeffDet x * (P.nilradicalDet m : ℂ) := by
  rw [nilradicalCoeffDet, P.nilradicalCoeffMatrix_inv_mul x m hm, Matrix.det_mul,
    ← RingHom.map_det, LinearMap.det_toMatrix, Complex.ofRealHom_eq_coe, nilradicalDet_apply,
    nilradicalCoeffDet]

/-- **`φ(1) ≠ 0`**: `C(1)` is the Gram matrix of the basis `n` for the positive definite form
`(a, b) ↦ B(a, b†)`. -/
theorem nilradicalCoeffDet_one_ne_zero : P.nilradicalCoeffDet 1 ≠ 0 := by
  set n := P.nilradicalBasis
  let B : Matrix (Fin (finrank ℝ P.nilradical)) (Fin (finrank ℝ P.nilradical)) ℝ :=
    fun i j => traceForm (n i : 𝔸) (R.dagger (n j))
  have hC : P.nilradicalCoeffMatrix 1 = Complex.ofRealHom.mapMatrix B := by
    ext i j
    simp only [nilradicalCoeffMatrix, RealReductiveGroup.adCoeff_apply, R.ad_one]
    rfl
  rw [nilradicalCoeffDet, hC, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Ne,
    Complex.ofReal_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, hBv⟩
  apply hv
  have hR : ∀ (s : Finset (Fin (finrank ℝ P.nilradical))) (X : 𝔸),
      traceForm X (R.dagger (∑ j ∈ s, v j • (n j : 𝔸))) =
        ∑ j ∈ s, traceForm X (R.dagger (n j)) * v j := by
    intro s X
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      exact (traceForm_comm _ _).trans (traceForm_zero_left _)
    | cons l s hl ih =>
      rw [Finset.sum_cons, Finset.sum_cons, map_add, map_smul, traceForm_add_right,
        traceForm_smul_right, ih, mul_comm]
  have hL : ∀ (s : Finset (Fin (finrank ℝ P.nilradical))) (Y : 𝔸),
      traceForm (∑ j ∈ s, v j • (n j : 𝔸)) Y = ∑ j ∈ s, v j * traceForm (n j : 𝔸) Y := by
    intro s Y
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact traceForm_zero_left Y
    | cons l s hl ih =>
      rw [Finset.sum_cons, Finset.sum_cons, traceForm_add_left, ih, traceForm_smul_left]
  set w : 𝔸 := ∑ j, v j • (n j : 𝔸) with hw_def
  have hrow : ∀ i, traceForm (n i : 𝔸) (R.dagger w) = 0 := by
    intro i
    have h := congrFun hBv i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B] at h
    rw [hw_def, hR]
    exact h
  have hw : traceForm (R.dagger w) w = 0 := by
    rw [traceForm_comm]
    conv_lhs => arg 1; rw [hw_def]
    rw [hL]
    simp only [hrow, mul_zero, Finset.sum_const_zero]
  have hw0 : w = 0 := by
    by_contra hne
    exact (traceForm_dagger_self_pos (R := R) hne).ne' hw
  have hsum : ∑ j, v j • n j = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa only [Submodule.coe_smul, Submodule.coe_zero] using hw0
  exact funext fun j => (Fintype.linearIndependent_iff.mp n.linearIndependent) v hsum j

/-- `φ` is a combination of products of `N = dim 𝔫` matrix coefficients. -/
theorem nilradicalCoeffDet_mem_adCoeffSpan_pow :
    P.nilradicalCoeffDet ∈ R.adCoeffSpan ^ finrank ℝ P.nilradical := by
  have e : P.nilradicalCoeffDet = ∑ σ : Equiv.Perm (Fin (finrank ℝ P.nilradical)),
      Equiv.Perm.sign σ • ∏ i, R.adCoeff (P.nilradicalBasis (σ i))
        (R.dagger (P.nilradicalBasis i)) := by
    funext x
    simp only [nilradicalCoeffDet, Matrix.det_apply, Finset.sum_apply, Pi.smul_apply,
      Finset.prod_apply, nilradicalCoeffMatrix]
  rw [e]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h := Submodule.prod_mem_pow_card R.adCoeffSpan Finset.univ
    (fun i => R.adCoeff (P.nilradicalBasis (σ i)) (R.dagger (P.nilradicalBasis i)))
    (fun i _ => R.adCoeff_mem_adCoeffSpan _ _)
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-! ### The space of translates of an even power of `φ` -/

/-- **The space of left translates of `φ^{2j}`**: the complex span of the functions
`x ↦ φ(g⁻¹ x)^{2j}`, `g ∈ G`. -/
def nilradicalCoeffSpace (j : ℕ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun g : G => funLeftTranslate g (P.nilradicalCoeffDet ^ (2 * j)))

theorem funLeftTranslate_mem_nilradicalCoeffSpace (j : ℕ) (g : G) :
    funLeftTranslate g (P.nilradicalCoeffDet ^ (2 * j)) ∈ P.nilradicalCoeffSpace j :=
  Submodule.subset_span ⟨g, rfl⟩

theorem nilradicalCoeffSpace_le_adCoeffSpan_pow (j : ℕ) :
    P.nilradicalCoeffSpace j ≤ R.adCoeffSpan ^ (finrank ℝ P.nilradical * (2 * j)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  refine R.funLeftTranslate_mem_adCoeffSpan_pow g _ ?_
  rw [pow_mul R.adCoeffSpan]
  exact Submodule.pow_mem_pow (R.adCoeffSpan ^ finrank ℝ P.nilradical)
    P.nilradicalCoeffDet_mem_adCoeffSpan_pow (2 * j)

instance finiteDimensional_nilradicalCoeffSpace (j : ℕ) :
    FiniteDimensional ℂ (P.nilradicalCoeffSpace j) :=
  Submodule.finiteDimensional_of_le (P.nilradicalCoeffSpace_le_adCoeffSpan_pow j)

theorem nilradicalCoeffSpace_le_adCoeffAlgebra (j : ℕ) :
    P.nilradicalCoeffSpace j ≤ Subalgebra.toSubmodule R.adCoeffAlgebra :=
  (P.nilradicalCoeffSpace_le_adCoeffSpan_pow j).trans (R.adCoeffSpan_pow_le_adCoeffAlgebra _)

theorem continuous_of_mem_nilradicalCoeffSpace {j : ℕ} {f : G → ℂ}
    (hf : f ∈ P.nilradicalCoeffSpace j) : Continuous f :=
  R.continuous_of_mem_adCoeffAlgebra (P.nilradicalCoeffSpace_le_adCoeffAlgebra j hf)

theorem isSmoothAlong_of_mem_nilradicalCoeffSpace {j : ℕ} {f : G → ℂ}
    (hf : f ∈ P.nilradicalCoeffSpace j) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) f :=
  R.isSmoothAlong_of_mem_adCoeffAlgebra (P.nilradicalCoeffSpace_le_adCoeffAlgebra j hf)

/-- The space of translates is stable under left translation. -/
theorem funLeftTranslate_mem_nilradicalCoeffSpace_of_mem {j : ℕ} (g : G) {f : G → ℂ}
    (hf : f ∈ P.nilradicalCoeffSpace j) : funLeftTranslate g f ∈ P.nilradicalCoeffSpace j := by
  have h : (P.nilradicalCoeffSpace j).map (funLeftTranslate g).toLinearMap ≤
      P.nilradicalCoeffSpace j := by
    rw [nilradicalCoeffSpace, Submodule.map_span_le]
    rintro _ ⟨h, rfl⟩
    change funLeftTranslate g (funLeftTranslate h (P.nilradicalCoeffDet ^ (2 * j))) ∈
      P.nilradicalCoeffSpace j
    rw [funLeftTranslate_mul]
    exact P.funLeftTranslate_mem_nilradicalCoeffSpace j _
  exact h ⟨f, hf, rfl⟩

/-- **Right covariance**: every `f` in the space of translates of `φ^{2j}` satisfies
`f(x s) = det(Ad(s)|𝔫)^{2j} f(x)` for `s ∈ Z_G(A) N`. -/
theorem mem_nilradicalCoeffSpace_mul {j : ℕ} {f : G → ℂ} (hf : f ∈ P.nilradicalCoeffSpace j)
    (x : G) (s : P.inducingSubgroup) :
    f (x * s) = (P.nilradicalDet s : ℂ) ^ (2 * j) * f x := by
  induction hf using Submodule.span_induction generalizing x with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    simp only [funLeftTranslate_apply, Pi.pow_apply, ← mul_assoc, P.nilradicalCoeffDet_mul,
      mul_pow]
  | zero => simp only [Pi.zero_apply, mul_zero]
  | add f f' _ _ hf hf' => simp only [Pi.add_apply, hf, hf', mul_add]
  | smul c f _ hf => simp only [Pi.smul_apply, smul_eq_mul, hf]; ring

/-- The character `det(Ad(s)|𝔫)^{2j}` is `e^{4jρ(H(s))}`. -/
theorem nilradicalDet_pow_two_mul (j : ℕ) (s : P.inducingSubgroup) :
    (P.nilradicalDet s : ℂ) ^ (2 * j) =
      Complex.exp (((4 * j : ℕ) : ℂ) * (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) := by
  rw [pow_mul, ← Complex.ofReal_pow, P.nilradicalDet_sq, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Members of the space are right invariant under `Z_G(A)`-elements of `M`:
`f(x m) = f(x)` for `m ∈ Z_G(A) N` in the zero Levi subgroup. -/
theorem mem_nilradicalCoeffSpace_mul_of_mem_zeroLevi {j : ℕ} {f : G → ℂ}
    (hf : f ∈ P.nilradicalCoeffSpace j) (x : G) (m : P.inducingSubgroup)
    (hm : (m : G) ∈ P.zeroLeviSubgroup) : f (x * m) = f x := by
  rw [P.mem_nilradicalCoeffSpace_mul hf, pow_mul, ← Complex.ofReal_pow,
    P.nilradicalDet_sq_eq_one m hm, Complex.ofReal_one, one_pow, one_mul]

/-- `φ^{2j}` is left invariant under `m ∈ K ∩ M`. -/
theorem funLeftTranslate_nilradicalCoeffDet_pow (j : ℕ) (m : P.inducingSubgroup)
    (hmK : (m : G) ∈ R.maximalCompact) (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    funLeftTranslate (m : G) (P.nilradicalCoeffDet ^ (2 * j)) = P.nilradicalCoeffDet ^ (2 * j) := by
  funext x
  simp only [funLeftTranslate_apply, Pi.pow_apply, P.nilradicalCoeffDet_inv_mul x m hmK, mul_pow]
  rw [pow_mul (P.nilradicalDet m : ℂ), ← Complex.ofReal_pow, P.nilradicalDet_sq_eq_one m hm,
    Complex.ofReal_one, one_pow, mul_one]

/-- `x ↦ φ(g⁻¹ x)^{2j}` does not vanish at `x = g`. -/
theorem funLeftTranslate_nilradicalCoeffDet_pow_self_ne_zero (j : ℕ) (g : G) :
    funLeftTranslate g (P.nilradicalCoeffDet ^ (2 * j)) g ≠ 0 := by
  rw [funLeftTranslate_apply, inv_mul_cancel, Pi.pow_apply]
  exact pow_ne_zero _ P.nilradicalCoeffDet_one_ne_zero

end ParabolicPair

end Langlands.RealReductive
