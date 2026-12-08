import Langlands.Representation.Archimedean.AdjointFixedSpaceNeighborhood
import Langlands.Representation.Archimedean.AdjointPolynomialContinuation
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # A polynomial endomorphism with image in the regular adjoint fixed space -/

noncomputable section

open Filter Function Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold Polynomial Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {R : Type*} [CommRing R]

/-- Drop the first `r` coefficients of a polynomial and reduce the degrees
of the remaining terms by `r`. -/
def polynomialDropLowDegrees : ℕ → R[X] → R[X]
  | 0, p => p
  | r + 1, p => (polynomialDropLowDegrees r p).divX

@[simp] theorem coeff_polynomialDropLowDegrees (r j : ℕ) (p : R[X]) :
    (polynomialDropLowDegrees r p).coeff j = p.coeff (j + r) := by
  induction r generalizing j with
  | zero => simp [polynomialDropLowDegrees]
  | succ r ih =>
    rw [polynomialDropLowDegrees, Polynomial.coeff_divX, ih]
    congr 1
    omega

private theorem X_pow_mul_polynomialDropLowDegrees {r : ℕ} {p : R[X]}
    (h : ∀ j < r, p.coeff j = 0) : Polynomial.X ^ r * polynomialDropLowDegrees r p = p := by
  ext j
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hj
  · rw [coeff_polynomialDropLowDegrees, Nat.sub_add_cancel hj]
  · exact (h j (Nat.lt_of_not_ge hj)).symm

private theorem map_polynomialDropLowDegrees {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (p : R[X]) : (polynomialDropLowDegrees r p).map f = polynomialDropLowDegrees r (p.map f) := by
  ext j
  simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Evaluate the upper part of the characteristic polynomial at the endomorphism.
The discarded degrees specify the generalized fixed dimension when this is
applied to the adjoint operator minus the identity. -/
def fixedSpacePolynomialEnd (r : ℕ) (A : Module.End ℝ V) : Module.End ℝ V :=
  Polynomial.aeval A (polynomialDropLowDegrees r A.charpoly)

theorem fixedSpacePolynomialEnd_apply_of_mem_ker (r : ℕ) (A : Module.End ℝ V)
    {v : V} (hv : v ∈ LinearMap.ker A) :
    fixedSpacePolynomialEnd r A v = A.charpoly.coeff r • v := by
  have hv' : A v = (0 : ℝ) • v := by simpa using (show A v = 0 from hv)
  rw [fixedSpacePolynomialEnd, Module.End.aeval_apply_of_mem_apply_eq_smul hv',
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_polynomialDropLowDegrees, zero_add]

private theorem commute_fixedSpacePolynomialEnd (r : ℕ) (A : Module.End ℝ V) :
    Commute A (fixedSpacePolynomialEnd r A) :=
  Algebra.commute_of_mem_adjoin_self (Polynomial.aeval_mem_adjoin_singleton ℝ A)

private theorem mul_fixedSpacePolynomialEnd_eq_zero (r : ℕ) (A : Module.End ℝ V)
    (hA : ∀ j < r, A.charpoly.coeff j = 0)
    (hs : IsCompl (LinearMap.range A) (LinearMap.ker A)) :
    A * fixedSpacePolynomialEnd r A = 0 := by
  have hP : A ^ r * fixedSpacePolynomialEnd r A = 0 := by
    have h := congrArg (Polynomial.aeval A)
      (X_pow_mul_polynomialDropLowDegrees hA)
    simpa [fixedSpacePolynomialEnd, LinearMap.aeval_self_charpoly] using h
  ext v
  let w := fixedSpacePolynomialEnd r A v
  have hw : w ∈ A.maxGenEigenspace 0 := by
    have h := LinearMap.congr_fun hP v
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨r, by simpa only [zero_smul, sub_zero, Module.End.mul_apply, LinearMap.zero_apply] using h⟩
  rw [maxGenEigenspace_zero_eq_ker_of_isCompl_range_ker A hs] at hw
  exact hw

theorem isCompl_range_ker_of_mul_fixedSpacePolynomialEnd_eq_zero (r : ℕ)
    (A : Module.End ℝ V) (hr : A.charpoly.coeff r ≠ 0) (h : A * fixedSpacePolynomialEnd r A = 0) :
    IsCompl (LinearMap.range A) (LinearMap.ker A) := by
  apply (Submodule.isCompl_iff_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker A).ge).mpr
  rw [disjoint_iff_inf_le]
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  have h₀ : fixedSpacePolynomialEnd r A * A = 0 := (commute_fixedSpacePolynomialEnd r A).eq.symm.trans h
  have h₁ : A.charpoly.coeff r • A v = 0 := by
    rw [← fixedSpacePolynomialEnd_apply_of_mem_ker r A hv]
    exact LinearMap.congr_fun h₀ v
  have h₂ : A v = 0 := (smul_eq_zero.mp h₁).resolve_left hr
  simpa only [Submodule.mem_bot] using h₂

section Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

private def shiftedUniversalMatrix : Matrix n n (MvPolynomial (n × n) ℝ) :=
  Matrix.mvPolynomialX n n ℝ - 1

/-- The universal matrix obtained by evaluating the characteristic polynomial
after dropping its first `r` coefficients at the matrix of indeterminates
minus the identity. -/
def fixedSpacePolynomialMatrix (r : ℕ) : Matrix n n (MvPolynomial (n × n) ℝ) :=
  Polynomial.aeval (shiftedUniversalMatrix n)
    (polynomialDropLowDegrees r (shiftedUniversalMatrix n).charpoly)

private theorem evalMatrix_shiftedUniversalMatrix (M : Matrix n n ℝ) :
    (MvPolynomial.eval fun ij : n × n ↦ M ij.1 ij.2).mapMatrix (shiftedUniversalMatrix n) = M - 1 := by
  rw [shiftedUniversalMatrix, map_sub, map_one]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.mvPolynomialX]

private theorem eval_coeff_shiftedUniversalMatrix_charpoly (M : Matrix n n ℝ) (j : ℕ) :
    MvPolynomial.eval (fun ij : n × n ↦ M ij.1 ij.2) ((shiftedUniversalMatrix n).charpoly.coeff j) =
      (M - 1).charpoly.coeff j := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply,
    evalMatrix_shiftedUniversalMatrix]

private theorem evalMatrix_fixedSpacePolynomialMatrix (M : Matrix n n ℝ) (r : ℕ) :
    (MvPolynomial.eval fun ij : n × n ↦ M ij.1 ij.2).mapMatrix (fixedSpacePolynomialMatrix n r) =
      Polynomial.aeval (M - 1) (polynomialDropLowDegrees r (M - 1).charpoly) := by
  let ev := MvPolynomial.eval fun ij : n × n ↦ M ij.1 ij.2
  have he : (algebraMap ℝ (Matrix n n ℝ)).comp ev =
      ev.mapMatrix.comp (algebraMap (MvPolynomial (n × n) ℝ) (Matrix n n (MvPolynomial (n × n) ℝ))) := by
    apply RingHom.ext
    intro c
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [ev, Matrix.algebraMap_matrix_apply, h]
  rw [fixedSpacePolynomialMatrix, Polynomial.map_aeval_eq_aeval_map he,
    map_polynomialDropLowDegrees, ← Matrix.charpoly_map]
  change _ = _
  rw [show Matrix.map (shiftedUniversalMatrix n) ev = ev.mapMatrix (shiftedUniversalMatrix n) from rfl,
    evalMatrix_shiftedUniversalMatrix]

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "ι" => Fin (Module.finrank ℝ 𝔤)
local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "B(" g ")" => conjugationDifference (E := E) I (g : G)⁻¹

private theorem realAdjointMatrix_sub_one_eq_toMatrix (g : G) :
    realAdjointMatrix I g - 1 = LinearMap.toMatrixAlgEquiv 𝔟 (B(g)) := by
  rw [conjugationDifference, inv_inv, map_sub]
  change _ = (LinearMap.toMatrixAlgEquiv 𝔟) (groupTangentConjugation I g).toLinearMap -
    (LinearMap.toMatrixAlgEquiv 𝔟) (1 : Module.End ℝ 𝔤)
  rw [map_one]
  rfl

omit [LieGroup I ∞ G] in
private theorem charpoly_conjugationDifference_inv (g : G) :
    (B(g)).charpoly = shiftedAdjointCharpoly I g := by
  rw [conjugationDifference, inv_inv, shiftedAdjointCharpoly, Module.End.one_eq_id]

private theorem eval_coeff_shiftedUniversalMatrix_realAdjoint (g : G) (j : ℕ) :
    MvPolynomial.eval (fun ij : ι × ι ↦ realAdjointMatrix I g ij.1 ij.2)
      ((shiftedUniversalMatrix ι).charpoly.coeff j) = (shiftedAdjointCharpoly I g).coeff j := by
  rw [eval_coeff_shiftedUniversalMatrix_charpoly, realAdjointMatrix_sub_one_eq_toMatrix]
  rw [show (LinearMap.toMatrixAlgEquiv 𝔟 (B(g))).charpoly = (B(g)).charpoly from
    LinearMap.charpoly_toMatrix _ _, charpoly_conjugationDifference_inv]

theorem evalMatrix_fixedSpacePolynomialMatrix_realAdjoint (g : G) (r : ℕ) :
    (MvPolynomial.eval fun ij : ι × ι ↦ realAdjointMatrix I g ij.1 ij.2).mapMatrix
      (fixedSpacePolynomialMatrix ι r) = LinearMap.toMatrixAlgEquiv 𝔟 (fixedSpacePolynomialEnd r (B(g))) := by
  rw [evalMatrix_fixedSpacePolynomialMatrix, realAdjointMatrix_sub_one_eq_toMatrix, fixedSpacePolynomialEnd]
  rw [show (LinearMap.toMatrixAlgEquiv 𝔟 (B(g))).charpoly = (B(g)).charpoly from
    LinearMap.charpoly_toMatrix _ _]
  exact Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv 𝔟) _ _

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a group of the Harish-Chandra class, the minimum generalized adjoint
fixed dimension is the size of the split abelian fixed space in a neighborhood.
Dropping that many initial coefficients of the shifted adjoint characteristic
polynomial gives an endomorphism with image in the fixed space at every element. -/
theorem exists_regularAdjointFixedPolynomial (hG : IsHarishChandraClass (G := G) I)
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ r : ℕ, (∀ g : G, IsHarishChandraRegular I g ↔ adjointGeneralizedFixedDimension I g = r) ∧
      (∀ g : G, B(g) * fixedSpacePolynomialEnd r (B(g)) = 0) ∧
      ∃ a : G, ∀ᶠ g in 𝓝 a, HasSplitAbelianAdjointFixedSpace I g⁻¹ ∧
        adjointGeneralizedFixedDimension I g = r := by
  obtain ⟨a, ha⟩ := exists_hasSplitAbelianAdjointFixedSpace I hG
  let r := adjointGeneralizedFixedDimension I a⁻¹
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hinv : Tendsto (fun h : G ↦ h⁻¹) (𝓝 a⁻¹) (𝓝 a) := by
    simpa only [inv_inv] using (continuous_inv.continuousAt (x := a⁻¹)).tendsto
  have hpatch : ∀ᶠ h in 𝓝 a⁻¹, HasSplitAbelianAdjointFixedSpace I h⁻¹ ∧
      adjointGeneralizedFixedDimension I h = r := by
    filter_upwards [hinv.eventually (eventually_hasSplitAbelianAdjointFixedSpace_and_finrank_eq I ha)]
      with h hh
    simpa only [inv_inv] using hh
  have hlow (g : G) (j : ℕ) (hj : j < r) : (shiftedAdjointCharpoly I g).coeff j = 0 := by
    rw [← eval_coeff_shiftedUniversalMatrix_realAdjoint I g j]
    refine eval_realAdjointMatrix_eq_zero_of_eventuallyEq I hG.2.2.1 μ _ (a := a⁻¹) ?_ g
    filter_upwards [hpatch] with h hh
    rw [eval_coeff_shiftedUniversalMatrix_realAdjoint]
    apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    rw [← adjointGeneralizedFixedDimension_eq_natTrailingDegree, hh.2]
    exact hj
  have hmin (g : G) : r ≤ adjointGeneralizedFixedDimension I g := by
    rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree]
    exact Polynomial.le_natTrailingDegree (LinearMap.charpoly_monic _).ne_zero (hlow g)
  refine ⟨r, fun g ↦ ⟨fun hg ↦ le_antisymm (hg a⁻¹) (hmin g), ?_⟩, ?_, a⁻¹, hpatch⟩
  · intro hg h
    rw [hg]
    exact hmin h
  · intro g
    let M := (LinearMap.toMatrixAlgEquiv 𝔟)
    have hpol (h : G) :
        (MvPolynomial.eval fun ij : ι × ι ↦ realAdjointMatrix I h ij.1 ij.2).mapMatrix
          (shiftedUniversalMatrix ι * fixedSpacePolynomialMatrix ι r) =
        M (B(h) * fixedSpacePolynomialEnd r (B(h))) := by
      change _ = LinearMap.toMatrixAlgEquiv 𝔟 (B(h) * fixedSpacePolynomialEnd r (B(h)))
      rw [map_mul, evalMatrix_shiftedUniversalMatrix, evalMatrix_fixedSpacePolynomialMatrix_realAdjoint,
        realAdjointMatrix_sub_one_eq_toMatrix, map_mul]
    apply M.injective
    rw [map_zero, ← hpol]
    ext i j
    change (MvPolynomial.eval fun ij : ι × ι ↦ realAdjointMatrix I g ij.1 ij.2)
      ((shiftedUniversalMatrix ι * fixedSpacePolynomialMatrix ι r) i j) = 0
    refine eval_realAdjointMatrix_eq_zero_of_eventuallyEq I hG.2.2.1 μ _ (a := a⁻¹) ?_ g
    filter_upwards [hpatch] with h hh
    have hh₀ : B(h) * fixedSpacePolynomialEnd r (B(h)) = 0 :=
      mul_fixedSpacePolynomialEnd_eq_zero r (B(h))
        (by rw [charpoly_conjugationDifference_inv]; exact hlow h) hh.1.1
    have h' := hpol h
    rw [hh₀, map_zero] at h'
    exact congrFun (congrFun h' i) j

/-- At a Harish-Chandra regular element of a group of the Harish-Chandra class,
the range of `Ad(g) - 1` complements the fixed space of `Ad(g)`. -/
theorem isCompl_range_ker_conjugationDifference_inv_of_isHarishChandraRegular
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (g : G) (hg : IsHarishChandraRegular I g) :
    IsCompl (LinearMap.range (B(g))) (LinearMap.ker (B(g))) := by
  obtain ⟨r, hr, hP, -⟩ := exists_regularAdjointFixedPolynomial I hG μ
  apply isCompl_range_ker_of_mul_fixedSpacePolynomialEnd_eq_zero r (B(g)) _ (hP g)
  rw [← (hr g).mp hg, adjointGeneralizedFixedDimension_eq_natTrailingDegree,
    charpoly_conjugationDifference_inv]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem ker_conjugationDifference_inv (g : G) :
    LinearMap.ker (B(g)) = LinearMap.ker (conjugationDifference I g) := by
  let A (a : G) : E →L[ℝ] E := groupTangentConjugation I a
  have hker (a : G) : LinearMap.ker (B(a)) ≤ LinearMap.ker (conjugationDifference I a) := by
    intro x hx
    change A (a⁻¹)⁻¹ x - x = 0 at hx
    have h : A a x = x := by
      simpa only [inv_inv] using sub_eq_zero.mp hx
    have h' : A a⁻¹ (A a x) = x := groupTangentConjugation_inv_apply I a x
    rw [h] at h'
    exact sub_eq_zero.mpr h'
  exact le_antisymm (hker g) (by simpa only [inv_inv] using hker g⁻¹)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem range_conjugationDifference_inv (g : G) :
    LinearMap.range (B(g)) = LinearMap.range (conjugationDifference I g) := by
  have hrange (a : G) : LinearMap.range (B(a)) ≤ LinearMap.range (conjugationDifference I a) := by
    rintro y ⟨x, rfl⟩
    let L (b : G) : E →L[ℝ] E := groupTangentConjugation I b
    refine ⟨-(L a x), ?_⟩
    change L a⁻¹ (-(L a x)) - -(L a x) = L (a⁻¹)⁻¹ x - x
    rw [map_neg, show L a⁻¹ (L a x) = x from groupTangentConjugation_inv_apply I a x, inv_inv]
    abel
  exact le_antisymm (hrange g) (by simpa only [inv_inv] using hrange g⁻¹)

/-- Every Harish-Chandra regular element of a group of the Harish-Chandra class
admits complementary orbit and centralizer parameter spaces. -/
theorem isCompl_conjugationDifference_of_isHarishChandraRegular
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (g : G) (hg : IsHarishChandraRegular I g) :
    IsCompl (LinearMap.range (conjugationDifference I g)) (LinearMap.ker (conjugationDifference I g)) := by
  rw [← range_conjugationDifference_inv I g, ← ker_conjugationDifference_inv I g]
  exact isCompl_range_ker_conjugationDifference_inv_of_isHarishChandraRegular I hG μ g hg

end Langlands.Archimedean
