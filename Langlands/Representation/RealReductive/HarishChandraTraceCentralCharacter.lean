import Langlands.Representation.Archimedean.CartanRadialDistribution
import Langlands.Representation.RealReductive.HarishChandraManifoldEnvelopingAction
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

/-! # The specified infinitesimal character in the trace distribution -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "𝔤" => GroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ U
local notation "Test" => ManifoldTestFunction I G

/-- Transport a central character along the exponential-chart enveloping algebra equivalence. -/
def expChartCentralCharacter (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Z →ₐ[ℂ] ℂ :=
  χ.comp (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv).symm.toAlgHom

variable (π : HilbertRepresentation G)

/-- The specified scalar on Harish-Chandra vectors is the scalar on all smooth
vectors, after transport into the tangent Lie algebra of the exponential chart. -/
theorem envelopingAction_eq_smul_of_harishChandraInfinitesimalCharacter
    (hR : R.IsInnerType) (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ)
    (z : Z) (v : Archimedean.smoothVectors I π.action) :
    (SmoothVectorManifold.envelopingAction I π.action z.val v : π.Space) =
      R.expChartCentralCharacter χ z • (v : π.Space) := by
  let e := LieEnvelopingEquiv.center R.expChartEnvelopingEquiv
  let z₀ := e.symm z
  have hz : R.expChartEnvelopingEquiv z₀.val = z.val := congrArg Subtype.val (e.apply_symm_apply z)
  have hAdj (g : G) : ∃ φ : U →ₐ[ℂ] U,
      (∀ (c : ℂ) (X : 𝔤), φ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] groupTangentConjugation I g X)) ∧
      φ z.val = z.val :=
    ⟨adjointEnveloping I g, adjointEnveloping_ι_tmul I g,
      adjointEnveloping_fixes_center I (R.hasInnerComplexAdjoint hR) g z.val
        (fun a => (Subalgebra.mem_center_iff.mp z.property a).symm)⟩
  obtain ⟨c, hc⟩ := SmoothVectorManifold.exists_smul_of_adjointInvariant I π.action
    hunit hirr z.val hAdj
  let : Nontrivial π.Space := hirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  obtain ⟨y, hy, hy₀⟩ := (dense_harishChandraSpace R π.toFrechet).exists_mem_open
    (isOpen_ne : IsOpen {v : π.Space | v ≠ 0}) ⟨x, hx⟩
  have hs := R.harishChandraIntoManifoldSmooth_enveloping π hadm z₀.val ⟨y, hy⟩
  rw [hχ z₀, Module.algebraMap_end_apply, map_smul, hz] at hs
  have hs' := congrArg Subtype.val hs
  rw [hc] at hs'
  change χ z₀ • y = c • y at hs'
  have hscalar : χ z₀ = c := smul_left_injective ℂ hy₀ hs'
  exact (hc v).trans (congrArg (· • (v : π.Space)) hscalar.symm)

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A trace distribution has the transported scalar of the Harish-Chandra module
as its central character. -/
theorem hasDistributionCentralCharacter_of_trace
    (hR : R.IsInnerType) (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ)
    (μ : Measure G) [μ.IsHaarMeasure] (T : Test →ₗ[ℂ] ℂ)
    (hT : ∀ f : Test,
      IsTraceClass (integratedManifoldTestAction I π.action π.continuous_action μ f) ∧
      T f = operatorTrace (integratedManifoldTestAction I π.action π.continuous_action μ f)) :
    HasDistributionCentralCharacter T (R.expChartCentralCharacter χ) := by
  intro z f
  let A := integratedManifoldTestAction I π.action π.continuous_action μ
  have hop : A (leftRegularTestEnvelopingAction I z.val f) =
      R.expChartCentralCharacter χ z • A f := by
    apply ContinuousLinearMap.ext
    intro v
    let w := smoothIntegratedManifoldTestAction I π.action π.continuous_action μ f v
    have h := congrArg Subtype.val
      (smoothIntegratedManifoldTestAction_enveloping_apply I π.action π.continuous_action μ z.val f v)
    exact h.trans (R.envelopingAction_eq_smul_of_harishChandraInfinitesimalCharacter π hR
      hirr hunit hadm χ hχ z w)
  rw [(hT (leftRegularTestEnvelopingAction I z.val f)).2, (hT f).2]
  change operatorTrace (A (leftRegularTestEnvelopingAction I z.val f)) =
    R.expChartCentralCharacter χ z * operatorTrace (A f)
  rw [hop, operatorTrace_smul _ _ (hT f).1]

end Langlands.RealReductive.RealReductiveGroup
