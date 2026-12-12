import Langlands.Representation.Archimedean.HarishChandraFixedTestNormTransport
import Langlands.Representation.Archimedean.RealAdjointDistributionUniqueness
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function LieAlgebra Module Polynomial TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
open private isCompl_adjoint_fixed from Langlands.Representation.Archimedean.HarishChandraFixedSliceForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
local notation "Based(" a ")" => FixedLieAlgebraWithBasisNorm I a
private abbrev eigenFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => eigenFixedModule I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))

variable {a : G}

/-- Transport a fixed slice distribution to the basis norm of the
    fixed Lie algebra. -/
def fixedSliceDistributionInBasisNorm {U : Opens Fixed(a)} (T : 𝓓'(U, ℂ)) :
    𝓓'(chartTarget (fixedLieAlgebraNormChart I U), ℂ) :=
  T.comp (fixedLieAlgebraNormTestEquiv I U).toContinuousLinearMap

set_option maxHeartbeats 1300000 in
/-- The regular restriction determines an invariant fixed slice
    distribution satisfying the constant quadratic eigen-equation. -/
theorem IsExponentialSliceQuadraticEigenDistribution.eq_zero_of_vanishingOn_regular
    [I.Boundaryless] (hclass : IsHarishChandraClass (G := G) I)
    {ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))}
    {U : Opens Fixed(a)} {T : 𝓓'(U, ℂ)} {eigenvalue : ℂ}
    (hT : IsExponentialSliceQuadraticEigenDistribution I hclass a ha T eigenvalue)
    (hreg : Distribution.IsVanishingOn T {x : Fixed(a) | LieAlgebra.IsRegular ℝ (show F(a) from x)}) :
    T = 0 := by
  let e := fixedLieAlgebraNormChart I U
  let J := fixedLieAlgebraNormTestEquiv I U
  let S := fixedSliceDistributionInBasisNorm I T
  let B : LinearMap.BilinForm ℝ (F(a)) := harishChandraFixedInvariantForm I hclass a
  let hB := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
  let b := finBasis ℝ (F(a))
  have hr : radical ℝ (F(a)) = center ℝ (F(a)) := by
    let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
    exact (hasCentralRadical_iff ℝ (F(a))).mp
      (hasCentralRadical_lieEquivFixedSubalgebra (groupTangentConjugationLieEquiv I a)
        (isCompl_adjoint_fixed I a ha))
  have hI : B.lieInvariant (F(a)) := by
    intro x y z
    rw [← lie_skew, map_neg, LinearMap.neg_apply, harishChandraFixedInvariantForm_apply_lie I hclass a]
  have hS : B.IsSymm := harishChandraFixedInvariantForm_isSymm I hclass a
  let regular : Set Based(a) := realAdjointRegularSet (F(a))
  have hSV : Distribution.IsVanishingOn S regular := by
    intro f hf
    change T (J f) = 0
    apply hreg
    intro x hx
    have hsupport := tsupport_pullbackChartTestCLM_subset e
      (fixedLieAlgebraNormEquiv I a).symm.contDiff.contDiffOn f
    obtain ⟨y, hy, rfl⟩ := hsupport hx
    exact hf hy
  let adjoint (x : F(a)) : Based(a) →L[ℝ] Based(a) := continuousRealLieAdjoint (L := F(a)) x
  have hSI : IsInvariantUnderLinearFields adjoint S := by
    intro x
    apply DFunLike.ext
    intro f
    let A : Based(a) →L[ℝ] Based(a) := continuousRealLieAdjoint (L := F(a)) x
    let K := exponentialSliceFixedAdjointField I a ha x
    change T (J (vectorFieldDivergenceTest A.contDiff.contDiffOn f)) = 0
    exact (congrArg (fun g : 𝓓(U, ℝ) => T g)
      (fixedLieAlgebraNormTestEquiv_adjointDivergenceTest I ha U x f)).trans
      (DFunLike.congr_fun (hT.1 x) (J f))
  have hEig : bilinFormLaplacianDistributionAction (E := Based(a)) B hB b S = eigenvalue • S := by
    apply DFunLike.ext
    intro f
    change T (J (bilinFormLaplacianTestCLM (E := Based(a)) B hB b f)) = eigenvalue * T (J f)
    exact (congrArg (fun g : 𝓓(U, ℝ) => T g)
      (fixedLieAlgebraNormTestEquiv_bilinFormLaplacianTestCLM I B hB b U f)).trans
      (DFunLike.congr_fun hT.2 (J f))
  have hP : IsBilinFormLaplacianPolynomialAnnihilator (X := Based(a)) B hB b S (X - C eigenvalue) := by
    unfold IsBilinFormLaplacianPolynomialAnnihilator
    rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, hEig, sub_self]
  have hz : S = 0 :=
    realAdjointDistribution_eq_zero_of_vanishingOn_regular (L := F(a)) hr B hI hB hS b
      hSI hSV (X_sub_C_ne_zero eigenvalue) hP
  apply DFunLike.ext
  intro f
  obtain ⟨g, rfl⟩ := J.surjective f
  exact DFunLike.congr_fun hz g

end Langlands.Archimedean
