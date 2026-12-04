import Langlands.Geometry.Building.KPMoyPrasadRootComparisonCommon
import Langlands.Geometry.Building.KPMoyPrasadUnitaryValue
import Langlands.Geometry.Building.RegularUnitExistence
import Langlands.GroupScheme.Examples.SU3RootUnitaryLatticeCurve
import Langlands.GroupScheme.Rational.RootHeisenbergChartAlgebraPoints
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockTransitions

/-! # The congruence representative in a unitary root chart

For a unitary root chart `Q`, the canonical lattice model of the restricted unitary group
at a real starting depth is a smooth model whose integral points map onto the root block.
Every point of its `n`-th congruence kernel is the value at `b = ϖⁿ` of a polynomial curve
with scaled unitary parameters. Comparing that curve with the chart polynomial on the
infinite set of integral scalars computes its generic tangent, and Kaletha–Prasad,
Proposition A.5.19, then identifies `b` times the tangent with the congruence comparison.
The result `exists_blockModel_congruence_representative` states this over any valuation
subring equal to the integer ring of the unramified base field.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm SU3Root
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G)

/-- **Congruence representatives from curves.** -/
theorem exists_congruenceLieHom_eq_mk_of_curves (hM : M.IsSmooth) {n m : ℕ+} (h : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (b : R) (hb : b ∈ IsLocalRing.maximalIdeal R ^ (n : ℕ))
    {T : Type*} (f : GenericLie R G → T) (V : rationalPoints G → T)
    (hcurve : ∀ y : M.congruenceKernelAt n,
      ∃ (w : Lie.AffinePoints M.group R[X]) (Y : M.LieModule),
        Y.toMul.val = Lie.affineMap M.group (aeval (TrivSqZeroExt.inr 1 : DualNumber R)) w ∧
        AffineWeil.sectionsCoeffEquiv R M.group y.val = Lie.affineMap M.group (aeval b) w ∧
        f (b • M.lieMap Y) = V (M.integralPointMap y.val))
    (g : M.congruenceSubgroupAt n) :
    ∃ Z : M.lieLatticeAt n,
      M.congruenceLieHom hM h hm g = Multiplicative.ofAdd (Submodule.Quotient.mk Z) ∧
        f Z = V g.val := by
  obtain ⟨y, rfl⟩ := (M.congruenceSubgroupEquiv n).surjective g
  obtain ⟨w, Y, hY, he, hv⟩ := hcurve y
  exact ⟨_, M.congruenceLieHom_of_curve hM h hm ⟨b, hb⟩ w y he Y hY, hv⟩

end Langlands.GroupScheme.IntegralModel

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

/-- Evaluation of the linear polynomial `a X` at `t`. -/
theorem aeval_C_mul_X_self {k : Type*} [CommRing k] (t a : k) :
    aeval t (Polynomial.C a * X) = t * a := by
  simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  exact mul_comm _ _

/-- Evaluation of the quadratic polynomial `a X + b X²` at `t`. -/
theorem aeval_C_mul_X_add_C_mul_X_sq_self {k : Type*} [CommRing k] (t a b : k) :
    aeval t (Polynomial.C a * X + Polynomial.C b * X ^ 2) = t * a + t ^ 2 * b := by
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

/-- The chart coordinates `A(c u)` and `B(c z + c² t) + H(c u, c u)` of a scaled unitary
parameter, coordinatewise. -/
theorem chartCoords_smul {k L : Type*} {_ : Field k} {_ : Field L} {_ : Algebra k L} {d m : ℕ}
    (A : L →ₗ[k] (Fin d → k)) (B : L →ₗ[k] (Fin m → k)) (H : L →ₗ[k] L →ₗ[k] (Fin m → k))
    (c : k) (u z t : L) :
    A (c • u) = (fun i => c * A u i) ∧
      B (c • z + c ^ 2 • t) + H (c • u) (c • u) =
        fun i => c * B z i + c ^ 2 * (B t + H u u) i := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · rw [map_smul, Pi.smul_apply, smul_eq_mul]
  · simp only [map_add, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

namespace Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B : MaximalUnramified.BuildingData F H} {a : B.IndivisibleRoot}
  (Q : ValuedUnitaryHeisenbergCoordinates B a.1)

local notation "K" => inertiaFixedField F
local notation "R" => Valuation.valuationSubring (MaximalUnramified.valuation F)
local notation "E" => Q.coords.base
local notation "L" => Q.coords.extension
local notation "W" => Q.coords.weilGroup
local notation "I" => ULift (Fin 2)

/-- The unitary chart homomorphism `ψ`, with its source written as the canonical restricted
unitary group `Q.coords.weilGroup` (the same group scheme, presented through the generic
restricted-scalars construction). -/
abbrev weilChart : Q.coords.weilGroup ⟶ Q.U := by
  with_reducible exact Q.chartData.ψ

/-- The root-group inclusion `R_{E/K} U_{L/E} → H`, with its source written as the canonical
restricted unitary group `Q.coords.weilGroup`. -/
abbrev weilInclusion : Q.coords.weilGroup ⟶ H := by
  with_reducible exact Q.coords.inclusion

/-- The chart homomorphism followed by the representative of the root group is the inclusion. -/
theorem weilChart_comp : Q.weilChart ≫ Q.jU = Q.weilInclusion := by
  with_reducible exact Q.comp_eq

/-- The inclusion with the canonical source still represents the root subgroup. -/
theorem isRootSubgroup_weilInclusion :
    (RelativeRoot.subgroup B.i a.1).IsRepresentedBy Q.weilInclusion := by
  with_reducible exact Q.coords.isRootSubgroup

/-- The chart homomorphism sends the parameter point of `(u, v)` to its chart point. -/
theorem weilChart_parameterPoint (hQ : Q.IsMoyPrasadChart)
    (p : rationalParameters E L) :
    rationalPoints.map Q.weilChart (Q.parameterPoint p) =
      Q.normalForm.chartPoint Q.e Q.e' (Q.chartData.A p.first)
        (Q.chartData.B p.second + Q.chartData.H p.first p.first) := by
  have h := hQ.2.1 p
  with_reducible
    exact (congrArg (rationalPoints.map Q.chartData.ψ) (Q.coords.pointsEquiv_symm_eq p)).trans h

/-- The chart homomorphism sends a rational point of the restricted unitary group to the chart
point of its unitary parameter. -/
theorem weilChart_point (hQ : Q.IsMoyPrasadChart) (z : rationalPoints Q.coords.weilGroup) :
    rationalPoints.map Q.weilChart z =
      Q.normalForm.chartPoint Q.e Q.e' (Q.chartData.A (Q.coords.pointsEquiv z).first)
        (Q.chartData.B (Q.coords.pointsEquiv z).second +
          Q.chartData.H (Q.coords.pointsEquiv z).first (Q.coords.pointsEquiv z).first) := by
  have h := Q.weilChart_parameterPoint hQ (Q.coords.pointsEquiv z)
  with_reducible
    exact (congrArg (rationalPoints.map Q.weilChart)
      (Q.coords.pointsEquiv.symm_apply_apply z)).symm.trans h

/-- Multiplication by the image of a scalar of `K` is the scalar action. -/
theorem algebraMap_mul_eq_smul (c : K) (z : L) :
    algebraMap E L (algebraMap K E c) * z = c • z := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K E L]

/-- The scaled unitary parameter `c z + c² t`, written with scalar actions. -/
theorem algebraMap_mul_add_sq_eq_smul (c : K) (z t : L) :
    algebraMap E L (algebraMap K E c) * z + algebraMap E L (algebraMap K E c) ^ 2 * t =
      c • z + c ^ 2 • t := by
  rw [← map_pow, ← map_pow, Q.algebraMap_mul_eq_smul, Q.algebraMap_mul_eq_smul]

set_option maxHeartbeats 10000000 in
/-- **The generic curve in the unitary chart.** If the values at all integral scalars `c` of a
curve `w` in an integral model have unitary parameters `(c u₀, c z₀ + c² λ u₀ σ(u₀))`, then the
generic curve followed by the chart homomorphism is the chart point of the polynomials
`A(u₀) X` and `B(z₀) X + (B(λ u₀ σ(u₀)) + H(u₀, u₀)) X²`. -/
theorem genericCurve_comp_eq_chartPolynomial (hQ : Q.IsMoyPrasadChart)
    (x : B.Apartment) [IsAffineHom Q.coords.weilGroup.X.hom] {O : ValuationSubring K}
    [Infinite O] (M : IntegralModel O K W)
    (w : Lie.AffinePoints M.group O[X]) (u₀ z₀ : L)
    (hw : ∀ c : O, ∃ y : M.integralSections,
      AffineWeil.sectionsCoeffEquiv O M.group y = Lie.affineMap M.group (aeval c) w ∧
      (Q.coords.pointsEquiv (M.integralPointMap y)).first =
        algebraMap E L (algebraMap K E (algebraMap O K c)) * u₀ ∧
      (Q.coords.pointsEquiv (M.integralPointMap y)).second =
        algebraMap E L (algebraMap K E (algebraMap O K c)) * z₀ +
          algebraMap E L (algebraMap K E (algebraMap O K c)) ^ 2 *
            (Q.coords.normalizedValuation_isRamified.traceOneMax * u₀ * conjugation E L u₀)) :
    M.genericCurve w ≫ Q.weilChart.hom.hom =
      Q.normalForm.algebraChartPoint Q.e Q.e' K[X] (fun i => C (Q.chartData.A u₀ i) * X)
        (fun i => C (Q.chartData.B z₀ i) * X +
          C ((Q.chartData.B (Q.coords.normalizedValuation_isRamified.traceOneMax * u₀ *
            conjugation E L u₀) + Q.chartData.H u₀ u₀) i) * X ^ 2) := by
  let : IsAffineHom Q.U.X.hom := Q.root_isAffineHom x
  let : IsAffine Q.U.X.left := isAffine_of_isAffineHom Q.U.X.hom
  apply AffinePointDescent.polynomial_ext (Set.range (algebraMap O K))
    (Set.infinite_range_of_injective (IsFractionRing.injective O K))
  rintro _ ⟨c, rfl⟩
  obtain ⟨y, he, hu, hz⟩ := hw c
  have hu₁ : (Q.coords.pointsEquiv (M.integralPointMap y)).first = algebraMap O K c • u₀ :=
    hu.trans (Q.algebraMap_mul_eq_smul _ _)
  have hz₁ := hz.trans (Q.algebraMap_mul_add_sq_eq_smul _ _ _)
  have he' := M.genericCurve_eval w c y he
  have hc := Q.weilChart_point hQ (M.integralPointMap y)
  rw [← InducedQuotientPointSurjectivity.affineMap_comp_hom, ← he',
    ← AffineWeil.sectionsCoeffEquiv_target, hc,
    ← Q.normalForm.algebraChartPoint_self Q.he Q.he',
    Q.normalForm.affineMap_algebraChartPoint Q.he Q.he']
  simp only [aeval_C_mul_X_self, aeval_C_mul_X_add_C_mul_X_sq_self]
  obtain ⟨hA, hB⟩ := chartCoords_smul Q.chartData.A Q.chartData.B Q.chartData.H
    (algebraMap O K c) u₀ z₀
    (Q.coords.normalizedValuation_isRamified.traceOneMax * u₀ * conjugation E L u₀)
  rw [hu₁, hz₁, hA, hB]

set_option maxHeartbeats 2000000 in
/-- **The Lie value of a scaled curve.** If the generic curve of `w` in the unitary chart has the
quadratic coordinates of `genericCurve_comp_eq_chartPolynomial`, `Y` is its integral tangent, and
`p` is the unitary parameter of its value at `b`, then the image of `b • Y` in the Lie algebra of
the ambient group is the corrected unitary value of `p`. -/
theorem moyPrasadLieValue_of_curve (hQ : Q.IsMoyPrasadChart) (x : B.Apartment)
    [IsAffineHom Q.coords.weilGroup.X.hom]
    {O : ValuationSubring K} (M : IntegralModel O K W) (w : Lie.AffinePoints M.group O[X])
    (u₀ z₀ : L)
    (h1 : M.genericCurve w ≫ Q.weilChart.hom.hom =
      Q.normalForm.algebraChartPoint Q.e Q.e' K[X] (fun i => C (Q.chartData.A u₀ i) * X)
        (fun i => C (Q.chartData.B z₀ i) * X +
          C ((Q.chartData.B (Q.coords.normalizedValuation_isRamified.traceOneMax * u₀ *
            conjugation E L u₀) + Q.chartData.H u₀ u₀) i) * X ^ 2))
    (Y : M.LieModule)
    (hY : Y.toMul.val = Lie.affineMap M.group (aeval (TrivSqZeroExt.inr 1 : DualNumber O)) w)
    (b : O) (p : rationalParameters E L)
    (hfirst : p.first = algebraMap E L (algebraMap K E (algebraMap O K b)) * u₀)
    (hsecond : p.second =
      algebraMap E L (algebraMap K E (algebraMap O K b)) * z₀ +
        algebraMap E L (algebraMap K E (algebraMap O K b)) ^ 2 *
          (Q.coords.normalizedValuation_isRamified.traceOneMax * u₀ * conjugation E L u₀)) :
    GenericLie.map O Q.weilInclusion (b • M.lieMap Y) = Q.moyPrasadLieValue hQ p := by
  let : IsAffineHom Q.U.X.hom := Q.root_isAffineHom x
  have hσ : conjugation E L (algebraMap E L (algebraMap K E (algebraMap O K b))) =
      algebraMap E L (algebraMap K E (algebraMap O K b)) := (conjugation E L).commutes _
  have hu₁ : p.first = algebraMap O K b • u₀ := hfirst.trans (Q.algebraMap_mul_eq_smul _ _)
  have hc : p.second - Q.coords.normalizedValuation_isRamified.traceOneMax *
      p.first * conjugation E L p.first = algebraMap O K b • z₀ := by
    rw [hsecond, hfirst, map_mul, hσ, ← Q.algebraMap_mul_eq_smul]
    ring
  have hpt : ((b • M.lieMap Y : GenericLie O W)).toMul.val ≫
      Q.weilChart.hom.hom = liePoint Q.he Q.he' (Q.chartPairing hQ)
        (Q.chartData.A p.first) (Q.chartData.B (p.second -
          Q.coords.normalizedValuation_isRamified.traceOneMax * p.first *
            conjugation E L p.first)) := by
    rw [M.smul_lieMap_toMul_val_of_curve w Y hY b,
      InducedQuotientPointSurjectivity.affineMap_comp_hom,
      h1,
      Q.normalForm.affineMap_algebraChartPoint_dualNumber Q.he Q.he' (Q.chartPairing hQ),
      hc, hu₁, map_smul, map_smul]
  rw [Q.moyPrasadLieValue_eq_map hQ p]
  exact Q.normalForm.map_eq_map_lieOf_of_val Q.he Q.he' (Q.chartPairing hQ) O
    (fixedFieldIntegers F)
    Q.weilChart Q.jU Q.weilInclusion Q.weilChart_comp _ _ _ hpt

set_option maxHeartbeats 3000000 in
/-- **Congruence representatives from scaled curves.** In an integral model of the restricted
unitary group over a valuation subring `O` with infinitely many elements, if every congruence
point is the value at `b` of a polynomial curve whose values at all `c ∈ O` have unitary
parameters `(c u₀, c z₀ + c² λ u₀ σ(u₀))`, then the corrected unitary coordinate is a
representative of the congruence comparison. -/
theorem congruence_representative_of_scaledCurves (hQ : Q.IsMoyPrasadChart) (x : B.Apartment)
    [IsAffineHom Q.coords.weilGroup.X.hom] {O : ValuationSubring K} [Infinite O]
    (M : IntegralModel O K W) (hM : M.IsSmooth)
    (n : ℕ+) (b : O) (hb : b ∈ IsLocalRing.maximalIdeal O ^ (n : ℕ))
    (hcurves : ∀ y : M.congruenceKernelAt n,
      ∃ (w : Lie.AffinePoints M.group O[X]) (u₀ z₀ : L) (Y : M.LieModule),
        Y.toMul.val = Lie.affineMap M.group (aeval (TrivSqZeroExt.inr 1 : DualNumber O)) w ∧
        AffineWeil.sectionsCoeffEquiv O M.group y.val = Lie.affineMap M.group (aeval b) w ∧
        ∀ c : O, ∃ y' : M.integralSections,
          AffineWeil.sectionsCoeffEquiv O M.group y' = Lie.affineMap M.group (aeval c) w ∧
          (Q.coords.pointsEquiv (M.integralPointMap y')).first =
            algebraMap E L (algebraMap K E (algebraMap O K c)) * u₀ ∧
          (Q.coords.pointsEquiv (M.integralPointMap y')).second =
            algebraMap E L (algebraMap K E (algebraMap O K c)) * z₀ +
              algebraMap E L (algebraMap K E (algebraMap O K c)) ^ 2 *
                (Q.coords.normalizedValuation_isRamified.traceOneMax * u₀ *
                  conjugation E L u₀))
    (g : M.congruenceSubgroupAt n) :
    ∃ Z : M.lieLatticeAt n,
      M.congruenceLieHom hM (congruenceLevel_le_double n) (congruenceDoubleLevel_bound n) g =
        Multiplicative.ofAdd (Submodule.Quotient.mk Z) ∧
      GenericLie.map O Q.weilInclusion Z =
        Q.moyPrasadLieValue hQ (Q.coords.pointsEquiv g.val) := by
  refine M.exists_congruenceLieHom_eq_mk_of_curves hM (congruenceLevel_le_double n)
    (congruenceDoubleLevel_bound n) b hb (GenericLie.map O Q.weilInclusion)
    (fun z => Q.moyPrasadLieValue hQ (Q.coords.pointsEquiv z)) (fun y => ?_) g
  obtain ⟨w, u₀, z₀, Y, hY, he, hw⟩ := hcurves y
  obtain ⟨y', he', hu, hz⟩ := hw b
  obtain rfl := (AffineWeil.sectionsCoeffEquiv O M.group).injective (he'.trans he.symm)
  exact ⟨w, Y, hY, he, Q.moyPrasadLieValue_of_curve hQ x M w u₀ z₀
    (Q.genericCurve_comp_eq_chartPolynomial hQ x M w u₀ z₀ hw) Y hY b _ hu hz⟩

/-- If an ideal is principal, so is its extension along an algebra map. -/
private theorem map_algebraMap_eq_span {A O : Type*} [CommRing A] [CommRing O] [Algebra A O]
    {J : Ideal A} {b : A} (h : J = Ideal.span {b}) :
    J.map (algebraMap A O) = Ideal.span {algebraMap A O b} := by
  rw [h, Ideal.map_span, Set.image_singleton]

set_option maxHeartbeats 2000000 in
/-- **The congruence representative in a unitary chart.** At any real starting depth `t`,
over a valuation subring `O` equal to the integer ring of the unramified base field, the
canonical unitary block model is a smooth model whose integral points map onto the root block
at `t`, and whose congruence comparison at level `n` has, for each congruence point, a
representative whose ambient value is the corrected unitary value of the point. -/
theorem exists_blockModel_congruence_representative
    (hQ : Q.IsMoyPrasadChart)
    (ha : 2 • a.1.val ∈ relativeRoots B.i)
    {O : ValuationSubring K} (hO : R = O) (x : B.Apartment) (t : ℝ) (n : ℕ+)
    [IsAffineHom Q.coords.weilGroup.X.hom] :
    ∃ M : IntegralModel O K W, ∃ hM : M.IsSmooth,
      (M.integralPoints.map (rationalPoints.map Q.weilInclusion) : Set (rationalPoints H)) =
        B.apartment.filtrationBlock x (fun _ => t) a.1 ∧
      ∀ g : M.congruenceSubgroupAt n, ∃ Z : M.lieLatticeAt n,
        M.congruenceLieHom hM (congruenceLevel_le_double n) (congruenceDoubleLevel_bound n) g =
          Multiplicative.ofAdd (Submodule.Quotient.mk Z) ∧
        GenericLie.map O Q.weilInclusion Z =
          Q.moyPrasadLieValue hQ (Q.coords.pointsEquiv g.val) := by
  let : Infinite (IsLocalRing.ResidueField R) := MaximalUnramified.infinite_residueField F
  have hinf : Infinite R := Infinite.of_surjective (IsLocalRing.residue R)
    (Ideal.Quotient.mk_surjective)
  obtain ⟨ϖ, -, hpow⟩ := IntegralModel.exists_valuationSubring_uniformizer
    (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
  have hb : ϖ ^ (n : ℕ) ∈ IsLocalRing.maximalIdeal R ^ (n : ℕ) := by
    rw [hpow]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hpts := Q.coords.blockModel_integralPoints_map hQ.1 ha x t
  have hJ := map_algebraMap_eq_span (O := Q.coords.integers) (hpow n)
  have key := IsRamifiedQuadraticValuation.exists_linearCurve_of_mem_congruenceKernelAt
    R K Q.coords.integers E L Q.coords.normalizedValuation_isRamified
    Q.coords.normalizedValuation_isValuationIntegers (Q.coords.latticeDepth x t)
    (2 * Q.coords.latticeDepth x (t / 2)) n
  subst hO
  refine ⟨Q.coords.blockModel x t, Q.coords.blockModel_isSmooth x t, ?_,
    Q.congruence_representative_of_scaledCurves hQ x (Q.coords.blockModel x t)
      (Q.coords.blockModel_isSmooth x t) n (ϖ ^ (n : ℕ)) ?_ (fun y => ?_)⟩
  · with_reducible_and_instances exact hpts
  · with_reducible_and_instances exact hb
  · with_reducible_and_instances exact key y _ hJ

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates
