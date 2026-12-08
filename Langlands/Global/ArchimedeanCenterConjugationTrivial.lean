import Langlands.Global.ArchimedeanCenterConjugationKernel
import Langlands.Representation.Archimedean.EnvelopingInduction
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The full archimedean group fixes the enveloping center

Conjugation by an element `g` of the archimedean group `GL_n(K_∞)` fixes every element of the
center of the universal enveloping algebra of its complexified Lie algebra.

The proof is analytic in the matrix `g`. Through the left regular representation of the real
algebra `M` of archimedean matrices, the Cayley–Hamilton theorem gives `g⁻¹ = c₀(g)⁻¹ • adj(g)`,
where `c₀(g)` is a real polynomial in `g`, nonzero on units, and `adj(g)` a polynomial map
`M → M`. For a fixed element `a` of the enveloping algebra and a linear form `ℓ`, the function
`g ↦ c₀(g)ᵏ ℓ(Ad(g) a)` is therefore, for `k` large, the restriction to the units of a real
analytic function on all of `M`. For central `a`, the open kernel of the conjugation action
(`isOpen_ker_centerConjugationHom`) makes this function equal to `c₀(g)ᵏ ℓ(a)` near the identity;
the identity theorem on the connected space `M` extends the equality to every invertible `g`.
-/

noncomputable section

universe u

open Filter Set
open scoped Classical TensorProduct Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArchimedeanGL

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "M" => ArchimedeanMatrix K n
local notation "d" => Module.finrank ℝ (ArchimedeanMatrix K n)

section CayleyHamilton

variable (K n) in
/-- The left regular representation of the real algebra of archimedean matrices, as real
`d × d` matrices in the chosen real basis `Module.finBasis ℝ M`. -/
def regularMatrix : M →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ M)).toAlgHom.comp (Algebra.lmul ℝ M)

theorem regularMatrix_injective : Function.Injective (regularMatrix K n) :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ M)).injective.comp Algebra.lmul_injective

/-- The coefficients of the characteristic polynomial of left multiplication by `A`. -/
def regularCharpolyCoeff (A : M) (i : ℕ) : ℝ :=
  (regularMatrix K n A).charpoly.coeff i

/-- Cayley–Hamilton for left multiplication: `A` is a root of the characteristic polynomial of its
regular matrix. -/
theorem aeval_regularCharpoly (A : M) :
    Polynomial.aeval A (regularMatrix K n A).charpoly = 0 := by
  apply regularMatrix_injective
  rw [← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]

/-- The polynomial companion of the inverse: `A * regularAdjugate A = c₀(A) • 1`. -/
def regularAdjugate (A : M) : M :=
  -∑ i ∈ Finset.range d, regularCharpolyCoeff A (i + 1) • A ^ i

theorem mul_regularAdjugate (A : M) :
    A * regularAdjugate A = regularCharpolyCoeff A 0 • (1 : M) := by
  have h := aeval_regularCharpoly A
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Finset.sum_range_succ', pow_zero] at h
  have hs : ∑ i ∈ Finset.range d, A * (regularCharpolyCoeff A (i + 1) • A ^ i) =
      ∑ i ∈ Finset.range d, (regularMatrix K n A).charpoly.coeff (i + 1) • A ^ (i + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, pow_succ']
    rfl
  rw [regularAdjugate, mul_neg, Finset.mul_sum, hs, eq_neg_of_add_eq_zero_left h, neg_neg]
  rfl

theorem regularCharpolyCoeff_zero_ne_zero {A : M} (hA : IsUnit A) :
    regularCharpolyCoeff A 0 ≠ 0 := by
  intro h0
  have hdet := Matrix.det_eq_sign_charpoly_coeff (regularMatrix K n A)
  have hu : IsUnit (regularMatrix K n A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.map (regularMatrix K n))
  change (regularMatrix K n A).det = _ * regularCharpolyCoeff A 0 at hdet
  rw [h0, mul_zero] at hdet
  rw [hdet] at hu
  exact not_isUnit_zero hu

/-- The inverse of a unit through the regular adjugate. -/
theorem units_inv_val_eq (u : Mˣ) :
    ((u⁻¹ : Mˣ) : M) = (regularCharpolyCoeff (u : M) 0)⁻¹ • regularAdjugate (u : M) := by
  have h := mul_regularAdjugate (u : M)
  have hc := regularCharpolyCoeff_zero_ne_zero u.isUnit
  calc ((u⁻¹ : Mˣ) : M)
      = (regularCharpolyCoeff (u : M) 0)⁻¹ •
          (((u⁻¹ : Mˣ) : M) * (regularCharpolyCoeff (u : M) 0 • (1 : M))) := by
        rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul, mul_one]
    _ = (regularCharpolyCoeff (u : M) 0)⁻¹ • regularAdjugate (u : M) := by
        rw [← h, ← mul_assoc, Units.inv_mul, one_mul]

/-- The entries of the regular matrix, as a real-linear map. -/
private def regularEntries : M →ₗ[ℝ] (Fin d × Fin d → ℝ) where
  toFun A ij := regularMatrix K n A ij.1 ij.2
  map_add' A B := by
    funext ij
    simp [map_add]
  map_smul' c A := by
    funext ij
    simp [map_smul]

theorem analyticOnNhd_regularCharpolyCoeff (i : ℕ) :
    AnalyticOnNhd ℝ (fun A : M => regularCharpolyCoeff A i) univ := by
  have h := AnalyticOnNhd.eval_linearMap (regularEntries (K := K) (n := n))
    ((Matrix.charpoly.univ ℝ (Fin d)).coeff i)
  have heq : (fun A : M => regularCharpolyCoeff A i) = fun A =>
      MvPolynomial.eval (regularEntries (K := K) (n := n) A)
        ((Matrix.charpoly.univ ℝ (Fin d)).coeff i) := by
    funext A
    change _ = MvPolynomial.eval₂Hom (RingHom.id ℝ) (regularEntries (K := K) (n := n) A)
      ((Matrix.charpoly.univ ℝ (Fin d)).coeff i)
    rw [Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  rw [heq]
  exact h

theorem analyticOnNhd_regularAdjugate :
    AnalyticOnNhd ℝ (fun A : M => regularAdjugate A) univ := by
  unfold regularAdjugate
  refine AnalyticOnNhd.neg ?_
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
  exact (analyticOnNhd_regularCharpolyCoeff (i + 1)).smul (analyticOnNhd_id.pow i)

end CayleyHamilton

local notation "coord" g:max =>
  ((archimedeanGLCoordinates K n g : ArchimedeanGL K n) : ArchimedeanMatrix K n)

/-- The conjugate `g X g⁻¹` through the regular adjugate. -/
theorem realLieAlgebraToMatrix_realLieConjugation_eq (g : InfiniteAdelicGL K n)
    (X : RealLieAlgebra K n) :
    realLieAlgebraToMatrix K n (realLieConjugation K n g X) =
      (regularCharpolyCoeff (coord g) 0)⁻¹ •
        ((coord g) * realLieAlgebraToMatrix K n X * regularAdjugate (coord g)) := by
  rw [realLieAlgebraToMatrix_realLieConjugation, map_inv, units_inv_val_eq, mul_smul_comm]

/-- `a` has polynomial conjugation orbits: for every linear form `ℓ` and every large enough `k`,
`g ↦ c₀(g)ᵏ ℓ(Ad(g) a)` is the restriction of a real analytic function on all matrices. -/
def HasPolynomialConjugationOrbit (a : EnvelopingAlgebra K n) : Prop :=
  ∀ ℓ : EnvelopingAlgebra K n →ₗ[ℂ] ℂ, ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → ∃ Q : M → ℂ,
    AnalyticOnNhd ℝ Q univ ∧ ∀ g : InfiniteAdelicGL K n,
      ((regularCharpolyCoeff (coord g) 0 : ℝ) : ℂ) ^ k' *
        ℓ (envelopingConjugation K n g a) = Q (coord g)

private theorem analyticOnNhd_coeffPow (k : ℕ) :
    AnalyticOnNhd ℝ (fun A : M => ((regularCharpolyCoeff A 0 : ℝ) : ℂ) ^ k) univ :=
  fun A _ => ((Complex.ofRealCLM.analyticAt _).comp
    (analyticOnNhd_regularCharpolyCoeff 0 A (mem_univ A))).pow k

theorem hasPolynomialConjugationOrbit_one :
    HasPolynomialConjugationOrbit (1 : EnvelopingAlgebra K n) := by
  intro ℓ
  refine ⟨0, fun k' _ => ⟨fun A => ((regularCharpolyCoeff A 0 : ℝ) : ℂ) ^ k' * ℓ 1,
    (analyticOnNhd_coeffPow k').mul analyticOnNhd_const, fun g => ?_⟩⟩
  rw [map_one]

theorem HasPolynomialConjugationOrbit.add {a b : EnvelopingAlgebra K n}
    (ha : HasPolynomialConjugationOrbit a) (hb : HasPolynomialConjugationOrbit b) :
    HasPolynomialConjugationOrbit (a + b) := by
  intro ℓ
  obtain ⟨ka, hka⟩ := ha ℓ
  obtain ⟨kb, hkb⟩ := hb ℓ
  refine ⟨max ka kb, fun k' hk' => ?_⟩
  obtain ⟨Qa, hQa, hQae⟩ := hka k' (le_of_max_le_left hk')
  obtain ⟨Qb, hQb, hQbe⟩ := hkb k' (le_of_max_le_right hk')
  refine ⟨fun A => Qa A + Qb A, hQa.add hQb, fun g => ?_⟩
  rw [map_add, map_add, mul_add, hQae g, hQbe g]

theorem HasPolynomialConjugationOrbit.smul (c : ℂ) {a : EnvelopingAlgebra K n}
    (ha : HasPolynomialConjugationOrbit a) : HasPolynomialConjugationOrbit (c • a) := by
  intro ℓ
  obtain ⟨k, hk⟩ := ha ℓ
  refine ⟨k, fun k' hk' => ?_⟩
  obtain ⟨Q, hQ, hQe⟩ := hk k' hk'
  refine ⟨fun A => c * Q A, analyticOnNhd_const.mul hQ, fun g => ?_⟩
  rw [map_smul, map_smul, smul_eq_mul]
  change _ = c * Q _
  rw [← hQe g]
  ring

theorem hasPolynomialConjugationOrbit_zero :
    HasPolynomialConjugationOrbit (0 : EnvelopingAlgebra K n) := by
  simpa using hasPolynomialConjugationOrbit_one.smul (K := K) (n := n) 0

/-- The conjugate of `ι(z ⊗ X) * a`, read by a linear form, in the coordinates of the conjugate
of `X` in the chosen real basis `Module.finBasis ℝ M`. -/
private theorem apply_envelopingConjugation_generator_mul (ℓ : EnvelopingAlgebra K n →ₗ[ℂ] ℂ)
    (z : ℂ) (X : RealLieAlgebra K n) (a : EnvelopingAlgebra K n) (g : InfiniteAdelicGL K n) :
    ℓ (envelopingConjugation K n g (envelopingGenerator K n (z ⊗ₜ[ℝ] X) * a)) =
      ((regularCharpolyCoeff (coord g) 0 : ℝ) : ℂ)⁻¹ *
        ∑ j, (((Module.finBasis ℝ M).repr
            ((coord g) * realLieAlgebraToMatrix K n X * regularAdjugate (coord g)) j : ℝ) : ℂ) *
          (ℓ ∘ₗ LinearMap.mulLeft ℂ (envelopingGenerator K n
            (z ⊗ₜ[ℝ] (realLieAlgebraToMatrix K n).symm (Module.finBasis ℝ M j))))
            (envelopingConjugation K n g a) := by
  set b := Module.finBasis ℝ M
  set c := regularCharpolyCoeff (coord g) 0
  set Y := (coord g) * realLieAlgebraToMatrix K n X * regularAdjugate (coord g)
  have hconj : realLieConjugation K n g X =
      (realLieAlgebraToMatrix K n).symm (c⁻¹ • Y) := by
    apply (realLieAlgebraToMatrix K n).injective
    rw [LinearEquiv.apply_symm_apply, realLieAlgebraToMatrix_realLieConjugation_eq]
  have hY : c⁻¹ • Y = ∑ j, (c⁻¹ * b.repr Y j) • b j := by
    conv_lhs => rw [← b.sum_repr Y]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  have htmul : z ⊗ₜ[ℝ] realLieConjugation K n g X =
      ∑ j, (((c⁻¹ * b.repr Y j : ℝ) : ℂ)) •
        (z ⊗ₜ[ℝ] (realLieAlgebraToMatrix K n).symm (b j)) := by
    rw [hconj, hY, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
  rw [map_mul, envelopingConjugation_generator, complexLieConjugation_tmul, htmul, map_sum,
    Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem HasPolynomialConjugationOrbit.generator_mul (z : ℂ) (X : RealLieAlgebra K n)
    {a : EnvelopingAlgebra K n} (ha : HasPolynomialConjugationOrbit a) :
    HasPolynomialConjugationOrbit (envelopingGenerator K n (z ⊗ₜ[ℝ] X) * a) := by
  intro ℓ
  set b := Module.finBasis ℝ M
  let ℓj : Fin d → EnvelopingAlgebra K n →ₗ[ℂ] ℂ := fun j =>
    ℓ ∘ₗ LinearMap.mulLeft ℂ (envelopingGenerator K n
      (z ⊗ₜ[ℝ] (realLieAlgebraToMatrix K n).symm (b j)))
  choose kj hkj using fun j => ha (ℓj j)
  refine ⟨Finset.univ.sup kj + 1, fun k' hk' => ?_⟩
  have hle : ∀ j, kj j ≤ k' - 1 := fun j =>
    le_trans (Finset.le_sup (f := kj) (Finset.mem_univ j)) (by omega)
  choose Q hQ hQe using fun j => hkj j (k' - 1) (hle j)
  let y : Fin d → M → ℂ := fun j A =>
    ((b.repr (A * realLieAlgebraToMatrix K n X * regularAdjugate A) j : ℝ) : ℂ)
  have hy : ∀ j, AnalyticOnNhd ℝ (y j) univ := by
    intro j A _
    have hlin : AnalyticAt ℝ (fun B : M => b.repr B j) (A * realLieAlgebraToMatrix K n X *
        regularAdjugate A) :=
      (LinearMap.toContinuousLinearMap (b.coord j)).analyticAt _
    have hprod : AnalyticAt ℝ (fun A : M => A * realLieAlgebraToMatrix K n X *
        regularAdjugate A) A :=
      (analyticAt_id.mul analyticAt_const).mul (analyticOnNhd_regularAdjugate A (mem_univ A))
    exact (Complex.ofRealCLM.analyticAt _).comp (hlin.comp (f := fun A : M =>
      A * realLieAlgebraToMatrix K n X * regularAdjugate A) hprod)
  refine ⟨fun A => ∑ j, y j A * Q j A,
    Finset.analyticOnNhd_fun_sum _ fun j _ => (hy j).mul (hQ j), fun g => ?_⟩
  have hc : ((regularCharpolyCoeff (coord g) 0 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (regularCharpolyCoeff_zero_ne_zero (Units.isUnit _))
  rw [apply_envelopingConjugation_generator_mul, ← mul_assoc,
    show k' = (k' - 1) + 1 by omega, pow_succ, mul_assoc _ _ (_ : ℂ)⁻¹, mul_inv_cancel₀ hc,
    mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hQe j g, mul_left_comm]

theorem HasPolynomialConjugationOrbit.mul_left (u : EnvelopingAlgebra K n) :
    ∀ a : EnvelopingAlgebra K n, HasPolynomialConjugationOrbit a →
      HasPolynomialConjugationOrbit (u * a) := by
  induction u using Langlands.Archimedean.InfinitesimalCharacter.envInduction with
  | algebraMap r =>
    intro a ha
    rw [← Algebra.smul_def]
    exact ha.smul r
  | ι x =>
    intro a ha
    change HasPolynomialConjugationOrbit (envelopingGenerator K n x * a)
    induction x using TensorProduct.inductionOn with
    | tmul z X => exact ha.generator_mul z X
    | add x y hx hy => rw [map_add, add_mul]; exact hx.add hy
  | mul u v hu hv =>
    intro a ha
    rw [mul_assoc]
    exact hu _ (hv a ha)
  | add u v hu hv =>
    intro a ha
    rw [add_mul]
    exact (hu a ha).add (hv a ha)

theorem hasPolynomialConjugationOrbit (a : EnvelopingAlgebra K n) :
    HasPolynomialConjugationOrbit a := by
  simpa using HasPolynomialConjugationOrbit.mul_left a 1 hasPolynomialConjugationOrbit_one

variable (K n) in
/-- **The full archimedean group fixes the enveloping center.** Conjugation by every
`g ∈ GL_n(K_∞)` is the identity on the center of the enveloping algebra. -/
theorem envelopingConjugation_centerInclusion (g : InfiniteAdelicGL K n)
    (z : EnvelopingCenter K n) :
    envelopingConjugation K n g (centerInclusion K n z) = centerInclusion K n z := by
  set a := centerInclusion K n z
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero]
  obtain ⟨k, hk⟩ := hasPolynomialConjugationOrbit a ℓ
  obtain ⟨Q, hQ, hQe⟩ := hk k le_rfl
  let c : M → ℂ := fun A => ((regularCharpolyCoeff A 0 : ℝ) : ℂ) ^ k
  let P : M → ℂ := fun A => Q A - c A * ℓ a
  have hP : AnalyticOnNhd ℝ P univ :=
    hQ.sub ((analyticOnNhd_coeffPow k).mul analyticOnNhd_const)
  -- the kernel of the conjugation action gives an open neighbourhood of `1` in matrices
  let N := (centerConjugationHom K n).ker
  let V : Set M := Units.val '' (archimedeanGLCoordinates K n '' (N : Set (InfiniteAdelicGL K n)))
  have hVo : IsOpen V :=
    Units.isOpenEmbedding_val.isOpenMap _
      ((archimedeanGLCoordinates K n).toHomeomorph.isOpenMap _ (isOpen_ker_centerConjugationHom K n))
  have hV1 : (1 : M) ∈ V := ⟨1, ⟨1, N.one_mem, map_one _⟩, rfl⟩
  have hPV : P =ᶠ[𝓝 (1 : M)] 0 := by
    filter_upwards [hVo.mem_nhds hV1] with A hA
    obtain ⟨_, ⟨h, hN, rfl⟩, rfl⟩ := hA
    have hfix : envelopingConjugation K n h a = a := by
      have h1 : centerConjugation K n h z = z := by
        have := congrArg (fun φ : EnvelopingCenter K n ≃ₐ[ℂ] EnvelopingCenter K n => φ z)
          (MonoidHom.mem_ker.mp hN)
        simpa [centerConjugationHom] using this
      have h2 := congrArg (centerInclusion K n) h1
      rwa [centerInclusion_centerConjugation] at h2
    change Q _ - c _ * ℓ a = 0
    rw [← hQe h, hfix, sub_self]
  have hP0 := hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_univ.isPreconnected
    (mem_univ 1) hPV (mem_univ (coord g))
  have hcg : c (coord g) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (regularCharpolyCoeff_zero_ne_zero (Units.isUnit _)))
  change Q _ - c _ * ℓ a = 0 at hP0
  rw [← hQe g, sub_eq_zero] at hP0
  exact mul_left_cancel₀ hcg hP0

variable (K n) in
/-- Conjugation by every element of the archimedean group is the identity of the enveloping
center. -/
theorem centerConjugation_eq_refl (g : InfiniteAdelicGL K n) :
    centerConjugation K n g = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro z
  apply Subtype.ext
  exact envelopingConjugation_centerInclusion K n g z

/-- **Statement.** For every number field `K` and every `n`, conjugation by every element of the
archimedean group `GL_n(K ⊗ ℝ)` is the identity on the center of the universal enveloping algebra
of its complexified Lie algebra. -/
def ArchimedeanCenterConjugationTrivialStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) (g : InfiniteAdelicGL K n),
    centerConjugation K n g = AlgEquiv.refl

/-- Proof of `ArchimedeanCenterConjugationTrivialStatement`. -/
theorem archimedeanCenterConjugationTrivial :
    ArchimedeanCenterConjugationTrivialStatement.{u} :=
  fun K _ _ n g => centerConjugation_eq_refl K n g

end Langlands.Global.ArchimedeanGL
