import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure
import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback
import Langlands.Shimura.Unitary.HarrisUnitaryCayleyChart
import Langlands.Analysis.Local.PolynomialZeroSet
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The singular set of `∏_i U(p_i, n - p_i)` is Haar-null

Let `G = productUnitaryGroup ι n p` with `ι` finite. A point of `G` is regular
(`IsRegularPoint`) when each of its factors has `n` distinct eigenvalues. The main result
`measure_setOf_not_isRegularPoint` says that the non-regular points form a null set for every
Haar measure on `G`.

The proof covers `G` by countably many Cayley charts `v ↦ g₀ (1 + X_v)(1 - X_v)⁻¹`
(`unitaryCayleyChart`), where `X_v` is the element of the Lie algebra `unitaryLie ι n p` with
coordinates `v` in a fixed basis. In such a chart a point is singular exactly when a complex
polynomial in the real coordinates vanishes (`isRegularPoint_unitaryCayleyChart_iff`): the
product over the factors of the resultant of the characteristic polynomial and its derivative
(`matrixSingularResultant`), evaluated on `g₀ (1 + X_v) adj(1 - X_v)`. This polynomial does not
vanish at some point of every chart (`exists_unitaryCayley_regular`, using a regular point of the
diagonal torus rotated by a suitable scalar), so its zero set is Lebesgue-null
(`ae_eval_ofReal_ne_zero`). The Haar measure is computed in each chart by a density
(`IsExpLieAlgebra.exists_isChartDensity_leftJacobian`), so the singular part of each chart image
is Haar-null.
-/

namespace Langlands.RealReductive

open MeasureTheory Polynomial

noncomputable section

section Resultant

variable {n : ℕ}

/-- The resultant of the characteristic polynomial of a square matrix and its derivative, with the
Sylvester sizes `n` and `n - 1`. Over `ℂ` it vanishes exactly when the matrix has a repeated
eigenvalue. -/
def matrixSingularResultant {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) : R :=
  resultant A.charpoly (derivative A.charpoly) n (n - 1)

theorem matrixSingularResultant_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    matrixSingularResultant (A.map f) = f (matrixSingularResultant A) := by
  rw [matrixSingularResultant, matrixSingularResultant, Matrix.charpoly_map, derivative_map,
    resultant_map_map]

/-- A complex matrix has `n` distinct eigenvalues exactly when `matrixSingularResultant` does not
vanish. -/
theorem roots_nodup_iff_matrixSingularResultant_ne_zero (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.roots.Nodup ↔ matrixSingularResultant A ≠ 0 := by
  have h1 : A.charpoly.natDegree = n := by simp
  have h2 : (derivative A.charpoly).natDegree = n - 1 := by
    rw [natDegree_derivative, h1]
  have hres := resultant_eq_zero_iff (f := A.charpoly) (g := derivative A.charpoly)
  rw [h1, h2] at hres
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  rw [nodup_roots_iff_of_splits hne (IsAlgClosed.splits _), matrixSingularResultant, Ne, hres]
  simp only [Separable, ne_eq, hne, not_false_eq_true, true_or, true_and, not_not]

/-- Scaling a matrix by a nonzero scalar rescales its characteristic polynomial. -/
theorem charpoly_smul_eq {K : Type*} [Field K] (s : K) (hs : s ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) :
    (s • A).charpoly = C (s ^ n) * A.charpoly.comp (C s⁻¹ * X) := by
  have hcomp : A.charpoly.comp (C s⁻¹ * X) =
      (((C s⁻¹ * X : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X])) - A.map C).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_compRingHom_apply, RingHom.map_det]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ hab, Matrix.one_apply_ne hab]
  have hdet := Matrix.det_smul (((C s⁻¹ * X : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X])) -
    A.map C) (C s)
  rw [Fintype.card_fin] at hdet
  rw [hcomp, map_pow, ← hdet, Matrix.charpoly]
  congr 1
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.map_apply, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply_eq, mul_one]
    rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hs, C_1, one_mul, C_mul]
  · simp [Matrix.charmatrix_apply_ne _ _ _ hab, Matrix.one_apply_ne hab, C_mul]

/-- Scaling a complex matrix by a nonzero scalar does not change whether its eigenvalues are
distinct. -/
theorem roots_nodup_smul_iff (s : ℂ) (hs : s ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    (s • A).charpoly.roots.Nodup ↔ A.charpoly.roots.Nodup := by
  have hu : IsUnit s⁻¹ := (inv_ne_zero hs).isUnit
  rw [charpoly_smul_eq s hs, roots_C_mul _ (pow_ne_zero _ hs),
    show C s⁻¹ * X = C s⁻¹ * X + C 0 by simp, roots_comp_C_mul_X_add_C _ _ _ hu]
  refine Multiset.nodup_map_iff_of_injective ?_
  intro x y hxy
  simpa [Ring.inverse_eq_inv', hs] using hxy

end Resultant

section RealPoints

variable {d : ℕ}

/-- The real part of the coefficients of a complex polynomial. -/
private def rePart (Q : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℝ :=
  ∑ u ∈ Q.support, MvPolynomial.monomial u (Q.coeff u).re

/-- The imaginary part of the coefficients of a complex polynomial. -/
private def imPart (Q : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℝ :=
  ∑ u ∈ Q.support, MvPolynomial.monomial u (Q.coeff u).im

private theorem eval_ofReal (Q : MvPolynomial (Fin d) ℂ) (v : Fin d → ℝ) :
    MvPolynomial.eval (fun k => (v k : ℂ)) Q =
      (MvPolynomial.eval v (rePart Q) : ℂ) + (MvPolynomial.eval v (imPart Q) : ℂ) * Complex.I := by
  rw [MvPolynomial.eval_eq, rePart, imPart, map_sum, map_sum]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  simp only [Finsupp.prod]
  push_cast
  conv_lhs => rw [← Complex.re_add_im (Q.coeff u)]
  ring

/-- A complex polynomial in real variables that does not vanish at one real point vanishes only on
a Lebesgue-null set. -/
theorem ae_eval_ofReal_ne_zero (Q : MvPolynomial (Fin d) ℂ) (v₁ : Fin d → ℝ)
    (h : MvPolynomial.eval (fun k => (v₁ k : ℂ)) Q ≠ 0) :
    ∀ᵐ v : Fin d → ℝ, MvPolynomial.eval (fun k => (v k : ℂ)) Q ≠ 0 := by
  rw [eval_ofReal] at h
  rw [volume_pi]
  by_cases hre : MvPolynomial.eval v₁ (rePart Q) = 0
  · have him : MvPolynomial.eval v₁ (imPart Q) ≠ 0 := by
      intro him
      apply h
      simp [hre, him]
    have hP : imPart Q ≠ 0 := by
      intro hz
      rw [hz, map_zero] at him
      exact him rfl
    filter_upwards [Langlands.Analysis.ae_eval_ne_zero volume d (imPart Q) hP] with v hv
    rw [eval_ofReal]
    intro hz
    apply hv
    have := congrArg Complex.im hz
    simpa using this
  · have hP : rePart Q ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hre
      exact hre rfl
    filter_upwards [Langlands.Analysis.ae_eval_ne_zero volume d (rePart Q) hP] with v hv
    rw [eval_ofReal]
    intro hz
    apply hv
    have := congrArg Complex.re hz
    simpa using this

end RealPoints

section Chart

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable (ι : Type*) [Fintype ι] (n : ℕ) (p : ι → ℕ)

open Langlands.Shimura Langlands.LinearLieGroup Topology

/-- The real dimension of the Lie algebra `unitaryLie ι n p`. -/
abbrev unitaryLieDim : ℕ := Module.finrank ℝ (unitaryLie ι n p)

/-- The chosen basis of the Lie algebra `unitaryLie ι n p`. -/
abbrev unitaryLieBasis : Module.Basis (Fin (unitaryLieDim ι n p)) ℝ (unitaryLie ι n p) :=
  Module.finBasis ℝ (unitaryLie ι n p)

/-- The element of the Lie algebra with coordinates `v` in `unitaryLieBasis`. -/
def unitaryLieVector (v : Fin (unitaryLieDim ι n p) → ℝ) : ProductMatrices ι n :=
  ((unitaryLieBasis ι n p).equivFun.symm v : unitaryLie ι n p)

variable {ι n p}

theorem unitaryLieVector_skew (v : Fin (unitaryLieDim ι n p) → ℝ) :
    productUnitaryInvolution ι n p (unitaryLieVector ι n p v) = -unitaryLieVector ι n p v :=
  (mem_unitaryLie_iff _).1 ((unitaryLieBasis ι n p).equivFun.symm v).2

theorem unitaryLieVector_apply (v : Fin (unitaryLieDim ι n p) → ℝ) (i : ι) (a c : Fin n) :
    unitaryLieVector ι n p v i a c =
      ∑ k, (v k : ℂ) * ((unitaryLieBasis ι n p k : unitaryLie ι n p) : ProductMatrices ι n) i a c := by
  rw [unitaryLieVector, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp only [Finset.sum_apply, Matrix.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    Matrix.smul_apply, Complex.real_smul]

theorem continuous_unitaryLieVector : Continuous (unitaryLieVector ι n p) := by
  have : unitaryLieVector ι n p = ((unitaryLie ι n p).subtype ∘ₗ
      (unitaryLieBasis ι n p).equivFun.symm.toLinearMap : _ →ₗ[ℝ] ProductMatrices ι n) := rfl
  rw [this]
  exact LinearMap.continuous_of_finiteDimensional _

theorem unitaryLieVector_equivFun (X : unitaryLie ι n p) :
    unitaryLieVector ι n p ((unitaryLieBasis ι n p).equivFun X) = X := by
  rw [unitaryLieVector, LinearEquiv.symm_apply_apply]

theorem unitaryLieVector_injective : Function.Injective (unitaryLieVector ι n p) := by
  intro v w h
  exact (unitaryLieBasis ι n p).equivFun.symm.injective (Subtype.ext h)

variable (ι n p) in
/-- The Cayley transform `(1 + Y)(1 - Y)⁻¹` of a skew element `Y` with `1 - Y` invertible, as a
point of `G = ∏_i U(p_i, n - p_i)`. -/
def unitaryCayleyPoint (Y : ProductMatrices ι n) (hY : productUnitaryInvolution ι n p Y = -Y)
    (h : IsUnit (1 - Y)) : productUnitaryGroup ι n p :=
  ⟨⟨cayleyTransform Y, productUnitaryInvolution ι n p (cayleyTransform Y),
    (cayleyTransform_mul_involution _ hY h).1, (cayleyTransform_mul_involution _ hY h).2⟩, by
      rw [AlgebraInvolution.mem_unitary_iff]
      exact (cayleyTransform_mul_involution _ hY h).1⟩

open Classical in
variable (ι n p) in
/-- The Cayley chart of `G` at `g₀`: `v ↦ g₀ (1 + X_v)(1 - X_v)⁻¹`, where `X_v` is the element of
the Lie algebra with coordinates `v`; it is `g₀` where `1 - X_v` is not invertible. -/
def unitaryCayleyChart (g₀ : productUnitaryGroup ι n p) (v : Fin (unitaryLieDim ι n p) → ℝ) :
    productUnitaryGroup ι n p :=
  if h : IsUnit (1 - unitaryLieVector ι n p v) then
    g₀ * unitaryCayleyPoint ι n p _ (unitaryLieVector_skew v) h
  else g₀

theorem unitaryCayleyChart_val (g₀ : productUnitaryGroup ι n p) {v : Fin (unitaryLieDim ι n p) → ℝ}
    (h : IsUnit (1 - unitaryLieVector ι n p v)) :
    unitaryMatrices ι n p (unitaryCayleyChart ι n p g₀ v) =
      unitaryMatrices ι n p g₀ * cayleyTransform (unitaryLieVector ι n p v) := by
  unfold unitaryCayleyChart
  split_ifs
  rfl

theorem isOpen_unitaryCayleyDomain :
    IsOpen {v : Fin (unitaryLieDim ι n p) → ℝ | IsUnit (1 - unitaryLieVector ι n p v)} := by
  have hc : Continuous fun v : Fin (unitaryLieDim ι n p) → ℝ =>
      (1 : ProductMatrices ι n) - unitaryLieVector ι n p v :=
    continuous_const.sub continuous_unitaryLieVector
  exact hc.isOpen_preimage _ (Units.isOpen (R := ProductMatrices ι n))

theorem contDiffOn_unitaryCayleyChart (g₀ : productUnitaryGroup ι n p) :
    ContDiffOn ℝ 1 (fun w => ((unitaryCayleyChart ι n p g₀ w :
      (ProductMatrices ι n)ˣ) : ProductMatrices ι n))
      {v | IsUnit (1 - unitaryLieVector ι n p v)} := by
  have hX : ContDiff ℝ 1 (unitaryLieVector ι n p) := by
    have : unitaryLieVector ι n p = ((unitaryLie ι n p).subtype ∘ₗ
        (unitaryLieBasis ι n p).equivFun.symm.toLinearMap : _ →ₗ[ℝ] ProductMatrices ι n) := rfl
    rw [this]
    exact (LinearMap.toContinuousLinearMap _).contDiff
  have hmain : ContDiffOn ℝ 1 (fun w => unitaryMatrices ι n p g₀ *
      ((1 + unitaryLieVector ι n p w) * Ring.inverse (1 - unitaryLieVector ι n p w)))
      {v | IsUnit (1 - unitaryLieVector ι n p v)} := by
    intro w hw
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const.mul
    apply (contDiffAt_const.add hX.contDiffAt).mul
    obtain ⟨u, hu⟩ := hw
    have hinv := contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) u
    rw [hu] at hinv
    exact hinv.comp w (contDiffAt_const.sub hX.contDiffAt)
  refine hmain.congr fun w hw => ?_
  exact unitaryCayleyChart_val g₀ hw

theorem injOn_unitaryCayleyChart (g₀ : productUnitaryGroup ι n p) :
    Set.InjOn (unitaryCayleyChart ι n p g₀) {v | IsUnit (1 - unitaryLieVector ι n p v)} := by
  intro v hv w hw hvw
  have h1 := congrArg (unitaryMatrices ι n p) hvw
  rw [unitaryCayleyChart_val g₀ hv, unitaryCayleyChart_val g₀ hw] at h1
  have h2 : cayleyTransform (unitaryLieVector ι n p v) =
      cayleyTransform (unitaryLieVector ι n p w) :=
    (Units.isUnit _).mul_left_cancel h1
  have h3 := congrArg cayleyInverse h2
  rw [cayleyInverse_cayleyTransform hv, cayleyInverse_cayleyTransform hw] at h3
  exact unitaryLieVector_injective h3

omit [Fintype ι] in
/-- A unit `k` with `k σ(k) = 1` also has `σ(k) k = 1`. -/
private theorem involution_mul_self_eq_one {k : (ProductMatrices ι n)ˣ}
    (hk : (k : ProductMatrices ι n) * productUnitaryInvolution ι n p k = 1) :
    productUnitaryInvolution ι n p k * (k : ProductMatrices ι n) = 1 := by
  have h1 : productUnitaryInvolution ι n p k = ((k⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) :=
    calc productUnitaryInvolution ι n p k
        = ((k⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) * ((k : ProductMatrices ι n) *
          productUnitaryInvolution ι n p k) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [hk, mul_one]
  rw [h1, Units.inv_mul]

omit [Fintype ι] in
/-- The inverse Cayley transform of a point `k` of `G` with `k + 1` invertible lies in the Lie
algebra. -/
theorem cayleyInverse_mem_unitaryLie (k : productUnitaryGroup ι n p)
    (hk : IsUnit (unitaryMatrices ι n p k + 1)) :
    cayleyInverse (unitaryMatrices ι n p k) ∈ unitaryLie ι n p := by
  have h1 : unitaryMatrices ι n p k * productUnitaryInvolution ι n p (unitaryMatrices ι n p k) = 1 :=
    ((productUnitaryInvolution ι n p).mem_unitary_iff k).1 k.2
  exact (mem_unitaryLie_iff _).2
    (involution_cayleyInverse _ h1 (involution_mul_self_eq_one h1) hk)

/-- The image under the Cayley chart at `g₀` of a neighbourhood of `0` is a neighbourhood of
`g₀`. -/
theorem unitaryCayleyChart_image_mem_nhds (g₀ : productUnitaryGroup ι n p)
    {V : Set (Fin (unitaryLieDim ι n p) → ℝ)} (hV : V ∈ 𝓝 0) :
    unitaryCayleyChart ι n p g₀ '' V ∈ 𝓝 g₀ := by
  set b := unitaryLieBasis ι n p
  set m : productUnitaryGroup ι n p → ProductMatrices ι n :=
    fun h => unitaryMatrices ι n p (g₀⁻¹ * h) with hm
  have hmc : Continuous m :=
    Units.continuous_val.comp (continuous_subtype_val.comp (continuous_const.mul continuous_id))
  have hm0 : m g₀ = 1 := by
    simp only [hm, inv_mul_cancel]
    rfl
  set κ : productUnitaryGroup ι n p → Fin (unitaryLieDim ι n p) → ℝ :=
    fun h => b.equivFun (subspaceProj (unitaryLie ι n p) (cayleyInverse (m h))) with hκ
  have hci : ContinuousAt (cayleyInverse (R := ProductMatrices ι n)) (m g₀) := by
    rw [hm0]
    exact (analyticAt_cayleyInverse (isUnit_one_add_one (R := ProductMatrices ι n))).continuousAt
  have hκc : ContinuousAt κ g₀ := by
    have hlin : Continuous fun Y : ProductMatrices ι n =>
        b.equivFun (subspaceProj (unitaryLie ι n p) Y) :=
      (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap).comp
        (subspaceProj (unitaryLie ι n p)).continuous
    exact hlin.continuousAt.comp (hci.comp hmc.continuousAt)
  have hκ0 : κ g₀ = 0 := by
    have h1 : cayleyInverse (1 : ProductMatrices ι n) = 0 := by
      have h := cayleyInverse_cayleyTransform (R := ProductMatrices ι n) (Y := 0) (by simp)
      rwa [cayleyTransform, add_zero, sub_zero, Ring.inverse_one, one_mul] at h
    have h2 : subspaceProj (unitaryLie ι n p) (0 : ProductMatrices ι n) = 0 := map_zero _
    simp only [hκ, hm0, h1, h2, map_zero]
  have hU : ∀ᶠ h in 𝓝 g₀, IsUnit (m h + 1) := by
    have hc : ContinuousAt (fun h => m h + 1) g₀ := (hmc.add continuous_const).continuousAt
    have hopen := Units.isOpen (R := ProductMatrices ι n)
    exact hc.preimage_mem_nhds (t := {x | IsUnit x})
      (by rw [hm0]; exact hopen.mem_nhds isUnit_one_add_one)
  filter_upwards [hκc.preimage_mem_nhds (by rw [hκ0]; exact hV), hU] with h hκV hu
  refine ⟨κ h, hκV, ?_⟩
  have hmem : cayleyInverse (m h) ∈ unitaryLie ι n p := cayleyInverse_mem_unitaryLie _ hu
  have hX : unitaryLieVector ι n p (κ h) = cayleyInverse (m h) := by
    have : subspaceProj (unitaryLie ι n p) (cayleyInverse (m h)) = ⟨_, hmem⟩ :=
      Subtype.ext (subspaceProj_of_mem hmem)
    simp only [hκ, this]
    exact unitaryLieVector_equivFun _
  have h1 : IsUnit (1 - unitaryLieVector ι n p (κ h)) := by
    rw [hX]
    exact (isUnit_one_sub_cayleyInverse hu).1
  apply Subtype.ext
  apply Units.ext
  change unitaryMatrices ι n p (unitaryCayleyChart ι n p g₀ (κ h)) = unitaryMatrices ι n p h
  rw [unitaryCayleyChart_val g₀ h1, hX, cayleyTransform_cayleyInverse hu, hm]
  change ((g₀ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) *
    (((g₀⁻¹ * h : productUnitaryGroup ι n p) : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) = _
  rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
  rfl

variable (ι n p) in
/-- The generic element `∑_k x_k X_k` of the Lie algebra, factor `i`, with polynomial entries in
the coordinates `x_k`. -/
def unitaryGenericLie (i : ι) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (unitaryLieDim ι n p)) ℂ) :=
  ∑ k, (MvPolynomial.X k : MvPolynomial (Fin (unitaryLieDim ι n p)) ℂ) •
    (((unitaryLieBasis ι n p k : unitaryLie ι n p) : ProductMatrices ι n) i).map MvPolynomial.C

variable (ι n p) in
/-- The polynomial in the Cayley coordinates at `g₀` whose nonvanishing at `v` characterizes the
regularity of the chart point: the product over the factors of `matrixSingularResultant` of
`g₀ (1 + X_v) adj(1 - X_v)`. -/
def unitaryCayleySingularPoly (g₀ : productUnitaryGroup ι n p) :
    MvPolynomial (Fin (unitaryLieDim ι n p)) ℂ :=
  ∏ i, matrixSingularResultant ((unitaryMatrices ι n p g₀ i).map MvPolynomial.C *
    (1 + unitaryGenericLie ι n p i) * (1 - unitaryGenericLie ι n p i).adjugate)

theorem eval_unitaryCayleySingularPoly (g₀ : productUnitaryGroup ι n p)
    (v : Fin (unitaryLieDim ι n p) → ℝ) :
    MvPolynomial.eval (fun k => (v k : ℂ)) (unitaryCayleySingularPoly ι n p g₀) =
      ∏ i, matrixSingularResultant (unitaryMatrices ι n p g₀ i *
        (1 + unitaryLieVector ι n p v i) * (1 - unitaryLieVector ι n p v i).adjugate) := by
  rw [unitaryCayleySingularPoly, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  set φ := MvPolynomial.eval (fun k => (v k : ℂ))
  rw [← matrixSingularResultant_map]
  congr 1
  have hX : φ.mapMatrix (unitaryGenericLie ι n p i) = unitaryLieVector ι n p v i := by
    ext a c
    rw [unitaryLieVector_apply, unitaryGenericLie, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [φ, Matrix.smul_apply]
  have hC : φ.mapMatrix ((unitaryMatrices ι n p g₀ i).map MvPolynomial.C) =
      unitaryMatrices ι n p g₀ i := by
    ext a c
    simp [φ]
  change φ.mapMatrix _ = _
  rw [map_mul, map_mul, RingHom.map_adjugate, map_add, map_sub, map_one, hX, hC]

/-- At a point `v` of the chart domain, the chart point is regular exactly when the singular
polynomial does not vanish at `v`. -/
theorem isRegularPoint_unitaryCayleyChart_iff (g₀ : productUnitaryGroup ι n p)
    {v : Fin (unitaryLieDim ι n p) → ℝ} (h : IsUnit (1 - unitaryLieVector ι n p v)) :
    IsRegularPoint ι n p (unitaryCayleyChart ι n p g₀ v) ↔
      MvPolynomial.eval (fun k => (v k : ℂ)) (unitaryCayleySingularPoly ι n p g₀) ≠ 0 := by
  rw [eval_unitaryCayleySingularPoly, Finset.prod_ne_zero_iff, IsRegularPoint]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_univ, true_implies]
  set Y := unitaryLieVector ι n p v
  set R := Ring.inverse (1 - Y)
  have hR1 : (1 - Y) * R = 1 := Ring.mul_inverse_cancel _ h
  have hR2 : R * (1 - Y) = 1 := Ring.inverse_mul_cancel _ h
  have hR1i : (1 - Y i) * R i = 1 := by simpa using congrFun hR1 i
  have hR2i : R i * (1 - Y i) = 1 := by simpa using congrFun hR2 i
  have hadj : (1 - Y i).adjugate = (1 - Y i).det • R i := by
    calc (1 - Y i).adjugate = (R i * (1 - Y i)) * (1 - Y i).adjugate := by rw [hR2i, one_mul]
      _ = R i * ((1 - Y i) * (1 - Y i).adjugate) := by rw [mul_assoc]
      _ = _ := by rw [Matrix.mul_adjugate, mul_smul_comm, mul_one]
  have hdet : (1 - Y i).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hR1i
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hval : unitaryMatrices ι n p (unitaryCayleyChart ι n p g₀ v) i =
      unitaryMatrices ι n p g₀ i * ((1 + Y i) * R i) := by
    rw [unitaryCayleyChart_val g₀ h]
    rfl
  have hN : unitaryMatrices ι n p g₀ i * (1 + Y i) * (1 - Y i).adjugate =
      (1 - Y i).det • unitaryMatrices ι n p (unitaryCayleyChart ι n p g₀ v) i := by
    rw [hval, hadj, Matrix.mul_smul, mul_assoc]
  rw [hN, ← roots_nodup_iff_matrixSingularResultant_ne_zero, roots_nodup_smul_iff _ hdet]

/-- Every point `h` of `G` with `g₀⁻¹ h + 1` invertible is a value of the Cayley chart at `g₀` on
its domain. -/
theorem exists_unitaryCayleyChart_eq (g₀ h : productUnitaryGroup ι n p)
    (hu : IsUnit (unitaryMatrices ι n p (g₀⁻¹ * h) + 1)) :
    ∃ v, IsUnit (1 - unitaryLieVector ι n p v) ∧ unitaryCayleyChart ι n p g₀ v = h := by
  have hmem := cayleyInverse_mem_unitaryLie _ hu
  have hX : unitaryLieVector ι n p ((unitaryLieBasis ι n p).equivFun ⟨_, hmem⟩) =
      cayleyInverse (unitaryMatrices ι n p (g₀⁻¹ * h)) := unitaryLieVector_equivFun _
  have h1 : IsUnit (1 - unitaryLieVector ι n p ((unitaryLieBasis ι n p).equivFun ⟨_, hmem⟩)) := by
    rw [hX]
    exact (isUnit_one_sub_cayleyInverse hu).1
  refine ⟨_, h1, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change unitaryMatrices ι n p (unitaryCayleyChart ι n p g₀ _) = unitaryMatrices ι n p h
  rw [unitaryCayleyChart_val g₀ h1, hX, cayleyTransform_cayleyInverse hu]
  change ((g₀ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) *
    (((g₀⁻¹ * h : productUnitaryGroup ι n p) : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) = _
  rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
  rfl

/-- The map `x ↦ e^{ix}` is injective on `[0, 1]`. -/
private theorem injOn_circlePoint_Icc : Set.InjOn circlePoint (Set.Icc (0 : ℝ) 1) := by
  have hmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    intro x hx
    have := Real.two_le_pi
    constructor <;> linarith [hx.1, hx.2]
  intro x hx y hy hxy
  have h := congrArg Complex.arg hxy
  simp only [circlePoint] at h
  rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 (hmem x hx),
    (toIocMod_eq_self _).2 (hmem y hy)] at h

/-- Every Cayley chart of `G` meets the regular set: some point of its domain is mapped to a regular
point. -/
theorem exists_unitaryCayley_regular (g₀ : productUnitaryGroup ι n p) :
    ∃ v, IsUnit (1 - unitaryLieVector ι n p v) ∧
      IsRegularPoint ι n p (unitaryCayleyChart ι n p g₀ v) := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := (dense_unitaryRegularAngles (ι := ι) (n := n)).nonempty
  set B : ProductMatrices ι n := unitaryMatrices ι n p g₀ with hB
  set D : ProductMatrices ι n := angleMatrices ι n θ₀ with hD
  set P : ι → ℂ[X] := fun i => ((X : ℂ[X]) • (D i).map C + (B i).map C).det with hP
  have hBu : ∀ i, IsUnit (B i) := Pi.isUnit_iff.1 (Units.isUnit _)
  have hP0 : ∀ i, P i ≠ 0 := by
    intro i h0
    have h := coeff_det_X_add_C_zero (D i) (B i)
    change (P i).coeff 0 = _ at h
    rw [h0, coeff_zero] at h
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (hBu i)).ne_zero h.symm
  have hevalP : ∀ (s : ℂ) i, (P i).eval s = (s • D i + B i).det := by
    intro s i
    change Polynomial.eval s (Matrix.det _) = _
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a c
    simp [Matrix.smul_apply]
    exact mul_comm _ _
  obtain ⟨z, ⟨α, -, rfl⟩, hz⟩ :=
    ((Set.infinite_image_iff injOn_circlePoint_Icc).2 (Set.Icc_infinite zero_lt_one)).exists_notMem_finset
      (Finset.univ.biUnion fun i => (P i).roots.toFinset)
  set t : productUnitaryGroup ι n p := torusPoint ι n p (θ₀ + fun _ => α) with ht
  have htD : unitaryMatrices ι n p t = circlePoint α • D := by
    funext i
    ext a c
    change angleMatrices ι n (θ₀ + fun _ => α) i a c = _
    by_cases hac : a = c
    · subst hac
      simp [angleMatrices, hD, circlePoint_add, mul_comm]
    · simp [angleMatrices, hD, hac]
  have htreg : IsRegularPoint ι n p t := by
    rw [ht, isRegularPoint_torusPoint_iff, unitaryVandermonde_ne_zero_iff]
    have hθ₀' : vandermonde ι n θ₀ ≠ 0 := hθ₀
    rw [unitaryVandermonde_ne_zero_iff] at hθ₀'
    intro i a c hac
    have hne : circlePoint α ≠ 0 := Complex.exp_ne_zero _
    apply hθ₀' i
    simp only [Pi.add_apply, circlePoint_add] at hac
    exact mul_right_cancel₀ hne hac
  have hu : IsUnit (unitaryMatrices ι n p (g₀⁻¹ * t) + 1) := by
    have he : unitaryMatrices ι n p (g₀⁻¹ * t) + 1 =
        ((g₀⁻¹ : productUnitaryGroup ι n p) : (ProductMatrices ι n)ˣ).val *
          (unitaryMatrices ι n p t + B) := by
      rw [mul_add]
      change _ = _ + ((g₀⁻¹ : productUnitaryGroup ι n p) : (ProductMatrices ι n)ˣ).val *
        ((g₀ : productUnitaryGroup ι n p) : (ProductMatrices ι n)ˣ).val
      rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [he]
    refine (Units.isUnit _).mul (Pi.isUnit_iff.2 fun i => ?_)
    rw [Pi.add_apply, htD, Pi.smul_apply, Matrix.isUnit_iff_isUnit_det, ← hevalP]
    refine IsUnit.mk0 _ fun h0 => hz ?_
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.2 ((mem_roots (hP0 i)).2 h0)⟩
  obtain ⟨v, hv, hvt⟩ := exists_unitaryCayleyChart_eq g₀ t hu
  exact ⟨v, hv, hvt ▸ htreg⟩

/-- In the Cayley coordinates at any point, the parameters of singular chart points form a
Lebesgue-null set. -/
theorem volume_unitaryCayleySingularPoly_eq_zero (g₀ : productUnitaryGroup ι n p) :
    volume {v : Fin (unitaryLieDim ι n p) → ℝ |
      MvPolynomial.eval (fun k => (v k : ℂ)) (unitaryCayleySingularPoly ι n p g₀) = 0} = 0 := by
  obtain ⟨v₁, hv₁, hreg⟩ := exists_unitaryCayley_regular g₀
  have h := ae_eval_ofReal_ne_zero _ v₁ ((isRegularPoint_unitaryCayleyChart_iff g₀ hv₁).1 hreg)
  rw [ae_iff] at h
  simpa only [ne_eq, not_not] using h

/-- **The singular set is null.** The points of `G = ∏_i U(p_i, n - p_i)` having a repeated
eigenvalue in some factor form a null set for every Haar measure on `G`. -/
theorem measure_setOf_not_isRegularPoint (μG : Measure (productUnitaryGroup ι n p))
    [μG.IsHaarMeasure] : μG {g | ¬ IsRegularPoint ι n p g} = 0 := by
  obtain ⟨κ, -, hκ⟩ := (isExpLieAlgebra_unitaryLie ι n p).exists_isChartDensity_leftJacobian μG
    (unitaryLieBasis ι n p)
  set Dom := {v : Fin (unitaryLieDim ι n p) → ℝ | IsUnit (1 - unitaryLieVector ι n p v)} with hDom
  have h0 : (0 : Fin (unitaryLieDim ι n p) → ℝ) ∈ Dom := by
    simp [hDom, unitaryLieVector]
  have hV := fun g => hκ (unitaryCayleyChart ι n p g) Dom isOpen_unitaryCayleyDomain
    (contDiffOn_unitaryCayleyChart g) 0 h0
  choose V hVsub hVopen hV0 hVd using hV
  set O : productUnitaryGroup ι n p → Set (productUnitaryGroup ι n p) :=
    fun g => interior (unitaryCayleyChart ι n p g '' V g) with hO
  have hOg : ∀ g, g ∈ O g := fun g => mem_interior_iff_mem_nhds.2
    (unitaryCayleyChart_image_mem_nhds g ((hVopen g).mem_nhds (hV0 g)))
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O fun g => isOpen_interior
  have hsub : {g | ¬ IsRegularPoint ι n p g} ⊆
      ⋃ g ∈ T, ({x | ¬ IsRegularPoint ι n p x} ∩ O g) := by
    intro x hx
    have hxT : x ∈ ⋃ g ∈ T, O g := by
      rw [hTU]
      exact Set.mem_iUnion.2 ⟨x, hOg x⟩
    obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hxT
    exact Set.mem_biUnion hg ⟨hx, hxg⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun g _ => ?_)
  set Z : Set (Fin (unitaryLieDim ι n p) → ℝ) :=
    {v | MvPolynomial.eval (fun k => (v k : ℂ)) (unitaryCayleySingularPoly ι n p g) = 0} with hZ
  have hZc : IsClosed Z := by
    refine isClosed_eq ?_ continuous_const
    exact (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply k))
  have hsub2 : {x | ¬ IsRegularPoint ι n p x} ∩ O g ⊆ unitaryCayleyChart ι n p g '' (V g ∩ Z) := by
    rintro x ⟨hx, hxO⟩
    obtain ⟨v, hv, rfl⟩ := interior_subset hxO
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hx ((isRegularPoint_unitaryCayleyChart_iff g (hVsub g hv)).2 hne)
  refine measure_mono_null hsub2 ?_
  rw [hVd g (V g ∩ Z) Set.inter_subset_left ((hVopen g).measurableSet.inter hZc.measurableSet)
    ((injOn_unitaryCayleyChart g).mono (Set.inter_subset_left.trans (hVsub g)))]
  exact setLIntegral_measure_zero _ _
    (measure_mono_null Set.inter_subset_right (volume_unitaryCayleySingularPoly_eq_zero g))

end Chart

end

end Langlands.RealReductive
