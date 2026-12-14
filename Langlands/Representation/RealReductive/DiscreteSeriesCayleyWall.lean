import Langlands.Representation.RealReductive.DiscreteSeriesWallCoefficients
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.CompactCartanExponentialProof

/-! # The regular Cayley wall formula from discrete series parameter data -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "K" => R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyComplexEquiv (And.left hh)
local notation "E" => R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)

/-- Transfer a parameter on the adjacent Cartan back to the split chart. -/
def splitWallParameter : (k →ₗ[ℝ] ℂ) →ₗ[ℂ] (h →ₗ[ℝ] ℂ) := R.cartanFormPullback T

variable (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  (lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)
local notation "Λ" => P.splitWallParameter hh lam
local notation "ν" => R.cartanSliceForm h Λ

theorem inverseCayleyForm_splitWallParameter : P.inverseCayleyForm hh.1 Λ = lam := by
  ext x
  rw [← R.complexCartanForm_one, ← R.complexCartanForm_one lam,
    inverseCayleyForm, R.complexCartanForm_pullback, LinearMap.comp_apply,
    splitWallParameter, R.complexCartanForm_pullback, LinearMap.comp_apply]
  simp
  exact congrArg (R.complexCartanForm lam) ((T).apply_symm_apply _)

include ht in
set_option maxHeartbeats 1300000 in
theorem splitWallParameter_coroots : R.IsCompactCorootTransport
    (fun lam₀ => R.cartanSliceForm h (P.splitWallParameter hh lam₀)) := by
  apply IsCompactCorootTransport.slice
  refine (R.isCompactCorootTransport_complexCartanForm ht).pullback E (T).toLinearEquiv
    (fun _ => rfl) ?_
  intro lam₀ y
  exact LinearMap.congr_fun (R.complexCartanForm_pullback T lam₀) y

set_option maxHeartbeats 1300000 in
theorem splitWallParameter_character {Δ : Set (k →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem k Δ) :
    R.cartanSliceParameterCharacter hh.1 ν = R.compactCartanCentralCharacter ht hΔ lam := by
  rw [← P.inverseCayleyForm_character hh.1 Λ, P.inverseCayleyForm_splitWallParameter hh lam]
  exact R.cartanSliceParameterCharacter_compact ht hΔ lam

variable [ConnectedSpace G]

include ht in
theorem splitWallParameter_regular (hp : R.IsHarishChandraParameter k lam)
    (hr : R.IsRegularParameter k lam) : IsRealCorootRegular ν := by
  obtain ⟨Δ,hΔ,_,hi⟩ := hp
  exact (P.splitWallParameter_coroots hh ht).regular ht hr
    (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hi)

include hα hb in
set_option maxHeartbeats 3800000 in
/-- For a topologically connected group of full real points, the discrete
series parameter on the compact inverse Cayley Cartan gives both wall formulas
with explicit coefficients for any regular choice of split chamber. -/
theorem exists_discreteSeriesCayleyWall
    [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
    [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hR : R.IsConnectedRealPoints) {μ : Measure R.zeroGroup} {π : HilbertRepresentation G}
    (hπ : R.IsDiscreteSeriesOfParameter k lam μ π)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H) :
    ∃ (Θ : R.zeroGroup → ℂ) (x Y : k) (D : R.CompactCartanSliceBasis k Y),
      IsRegularCharacterFunction π 1 μ Θ ∧ R.IsDiscreteSeriesCharacterFormula k lam Θ ∧
      R.exp (x : R.lieAlgebra) = (b : G) ∧ R.positiveRootsOfForm k lam = R.positiveRootsOf k Y ∧
      P.HasMatchedWallCoefficients hh hα Λ b
        (Θ ∘ (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)).symm) B C D.basis
        D.toWeightBasis (P.discreteSeriesWallCoefficient hh Λ ht lam x) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space G := R.t2Space
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hΔ := (compactCartanCharacterData R k ht).2.2.2.1 lam hπ.2.2.1
  have hχ := R.hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter ht hΔ hπ rfl
  rw [← P.splitWallParameter_character hh ht lam hΔ] at hχ
  obtain ⟨_,hp,hr,hμ,hirr,hd,η,Θ,hΘ,hf⟩ := hπ
  have hη : η = 1 := by
    ext a
    have ha : a = 1 := Subtype.ext (R.eq_one_of_mem_zeroGroup_of_mem_splitComponent
      R.isInnerType_of_connectedSpace (h₀.ge trivial) a.property)
    simp [ha]
  rw [hη] at hΘ
  obtain ⟨Y,hY,hpos⟩ := hΔ
  obtain ⟨D⟩ := R.nonempty_compactCartanSliceBasis k ht Y hY
  have hb' : (b : G) ∈ R.compactCartanSubgroup k := by
    apply R.mem_compactCartanSubgroup.mpr
    refine ⟨?_, R.mem_cartanSubgroup.mp (P.compactWallPoint hh hα hb).property⟩
    change (b : G) ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  obtain ⟨x,hx⟩ := compactCartanExponential R k ht ⟨b,hb'⟩
  have hk : (b : G) ∈ R.maximalCompact := by
    change R.exp (x : R.lieAlgebra) = (b : G) at hx
    rw [← hx]
    exact R.exp_mem_maximalCompact (ht.2 x.property)
  exact ⟨Θ,x,Y,D,hΘ,hf,hx,hpos,P.hasMatchedWallCoefficients_of_discreteSeriesFormula
    hh hα hb Λ ht lam hR h₀ hk B hX C D hpos x hx (P.splitWallParameter_regular hh ht lam hp hr)
    hirr (isTempered_of_isDiscreteSeries hd) hΘ hχ hf⟩

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
