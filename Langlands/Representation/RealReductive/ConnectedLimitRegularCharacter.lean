import Langlands.Representation.RealReductive.ConnectedLimitCartanBound
import Langlands.Representation.Archimedean.HarishChandraSplitBoundExtension

/-! # The regular character of an irreducible connected limit of discrete series -/
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter TopologicalSpace Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.Analysis Langlands.Algebra.HarishChandra Langlands.Algebra LieModule
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

/-- The Casimir eigen-equation is a particular central equation. -/
theorem exists_casimirEigenDistribution (hc : IsHarishChandraClass (G := G) I)
    {D : Test →ₗ[ℂ] ℂ} (hD : IsHarishChandraInvariantEigendistribution I D) :
    ∃ c : ℂ, IsHarishChandraCasimirEigenDistribution I hc D c := by
  obtain ⟨c, he⟩ := hD.2 (harishChandraCasimir I hc) (fun u =>
    ((Subalgebra.mem_center_iff.mp (harishChandraCasimir_mem_center I hc)) u).symm)
  exact ⟨c, hD.1, he⟩

variable [ConnectedSpace G]
namespace IsLimitOfDiscreteSeries

variable {R} {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

section Ambient
variable [MeasurableSpace G] [BorelSpace G]

/-- A choice of the smooth regular representative of the ambient trace distribution. -/
def regularTraceRepresentative (hirr : δ.IsIrreducible) : G → ℂ :=
  Classical.choose (hlim.exists_smoothRepresentative μ hirr)

theorem regularTraceRepresentative_spec (hirr : δ.IsIrreducible) :
    IsSmoothHaarRepresentativeOn I (hlim.ambientHaar μ) (hlim.manifoldTrace μ) Reg
      (hlim.regularTraceRepresentative μ hirr) :=
  Classical.choose_spec (hlim.exists_smoothRepresentative μ hirr)

variable [T2Space G] [SecondCountableTopology G]

set_option maxHeartbeats 1300000 in
/-- The trace identity for this representative holds on the full test space,
including tests whose support meets the singular set. -/
theorem isRegularCharacterFunction_regularTraceRepresentative (hirr : δ.IsIrreducible) :
    IsRegularCharacterFunction (R := R) δ 1 μ
      (hlim.regularTraceRepresentative μ hirr ∘ Subtype.val) := by
  let := hlim.ambientHaar_isHaarMeasure μ
  have hc := R.isHarishChandraClass R.isInnerType_of_connectedSpace
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  have hD := hlim.eigendistribution μ hirr
  have hθ := hlim.regularTraceRepresentative_spec μ hirr
  obtain ⟨c, he⟩ := R.exists_casimirEigenDistribution hc hD
  have hl := R.hasLocallyBoundedWeylNumerator_of_eigendistribution h₀ (hlim.ambientHaar μ) hD hθ
  refine hlim.regularCharacter_of_splitLocalHaar μ hθ fun a ha => ?_
  obtain ⟨M, -, hb⟩ := hl a
  exact he.exists_localHaar_of_bound I hc (hlim.ambientHaar μ) a ha hθ ⟨M, hb⟩

end Ambient

include hlim

/-- Existence of a regular character on the full zero group for every Haar measure. -/
theorem exists_regularCharacterFunction (hirr : δ.IsIrreducible) :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) δ 1 μ Θ := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact ⟨_, hlim.isRegularCharacterFunction_regularTraceRepresentative μ hirr⟩

/-- Only the Cartan signs for regular trace densities are needed for uniformity. -/
theorem exists_bounded_character_of_exponents (hirr : δ.IsIrreducible)
    (hsign : ∀ θ : G → ℂ, IsLocalRegularTraceDensity (R := R) δ 1 μ θ →
      R.HasNonpositiveCartanExponents.{u,v,j} θ) :
    ∃ (Θ : R.zeroGroup → ℂ) (M : ℝ), IsRegularCharacterFunction δ 1 μ Θ ∧ 0 ≤ M ∧
      ∀ x : R.zeroGroup, R.IsRegular (x : G) →
        Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ M := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := hlim.ambientHaar_isHaarMeasure μ
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  have hθ := hlim.regularTraceRepresentative_spec μ hirr
  obtain ⟨M, hM, hb⟩ := R.exists_uniform_bound_of_eigendistribution h₀ (hlim.ambientHaar μ)
    (hlim.eigendistribution μ hirr) hθ (hsign _ (hlim.localTrace_of_smoothRepresentative μ hθ))
  exact ⟨_, M, hlim.isRegularCharacterFunction_regularTraceRepresentative μ hirr, hM, fun x => hb x⟩

end IsLimitOfDiscreteSeries
end Langlands.RealReductive.RealReductiveGroup
