import Langlands.Correspondence.Laumon.FourierTraitRestrictionIsomorphisms
import Langlands.Correspondence.Laumon.StationaryPhaseEquivariance
import Langlands.Correspondence.Laumon.StationaryPhaseExchange
import Langlands.Correspondence.Laumon.StationaryPhaseNaturality
import Langlands.Correspondence.Laumon.StationaryPhaseProduct
import Langlands.Correspondence.Laumon.StationaryPhaseStalkCohomology
import Langlands.Correspondence.Laumon.StationaryPhaseTargetCohomology
import WeilConjectures.Tactic.TransportExact

/-!
# Stationary phase at infinity from the chart inputs

The trait restriction at infinity is invertible, so the strict target comparison is. With
the proper nearby exchange and the vanishing of the special restriction from chart
acyclicity, this gives the special-fibre comparison isomorphism. Its stalks are the
finite-support product with the canonical counit restrictions. The comparison is natural
and intertwines the arithmetic actions. Concentration of the target stalk then transfers
across the product to the vanishing stalks.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Pointwise

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A" => Over.left (fourierLine k)
local notation "f" => fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)

set_option maxHeartbeats 100000 in
/-- The stationary-phase product and its compatibility conditions at one input follow from
chart acyclicity and a system of vanishing-cycles maps. -/
theorem isInfiniteFourierStationaryPhase_of_chart_inputs
    (hA : InfiniteFourierChartAcyclicityStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc(A)⟦Λ⟧)
    (S : VanishingCyclesMaps (endStrictRingHom k) f) (hS : S.IsSystem) :
    IsInfiniteFourierStationaryPhase ℓ ψ S K := by
  have hV := isIso_infiniteFourierChartVanishingTriangle_mor₂ ℓ hA ψ hψ K
  have hE := isIso_infiniteFourierExchange ℓ ψ K (isIso_infiniteFourierTraitRestrictionMap ℓ ψ K)
    hV
  refine ⟨hV, fun U hU ↦ ?_, fun σ x x' hx hx' h ↦ ?_, fun K' g x hx ↦ ?_⟩
  · have hP := infiniteFourier_support_of_isIso_exchange ℓ hA ψ hψ K hE U hU
    unfold infiniteFourierStalkFan at hP
    transport_exact hP
  · have hQ := infiniteFourierStalkRestriction_equivariant_of_targetComparison ℓ ψ K σ S hS.2.1
      (infiniteFourierTargetComparison_equivariant ℓ ψ K σ) x x' hx hx' h
    unfold IsInfiniteFourierStalkRestrictionEquivariant at hQ
    transport_exact hQ
  · have hN := infiniteFourierStalkRestriction_naturality ℓ ψ g S hS.1 x hx
    unfold IsInfiniteFourierStalkRestrictionNatural at hN
    transport_exact hN

end Pointwise

/-- The two assertions of stationary phase at Fourier infinity follow from chart acyclicity
at infinity and the vanishing-cycles triangle with its compatible system of maps. -/
def FourierInfinityStationaryPhaseReductionStatement : Prop :=
  InfiniteFourierChartAcyclicityStatement.{u} → VanishingCyclesTriangleStatement.{u} →
    FourierInfinityStationaryPhaseStatement.{u}

set_option maxHeartbeats 100000 in
/-- With the chart inputs, the canonical stalk restrictions give the stationary-phase
product and the nearby and vanishing stalks for a perverse input concentrate in degree `−1`. -/
theorem fourierInfinityStationaryPhase_of_chart_inputs : FourierInfinityStationaryPhaseReductionStatement.{u} := by
  intro hA hTriangle k _ _ ℓ _ _ ψ hψ
  let f := fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
  obtain ⟨S, hS⟩ := (hTriangle k (endRing k) (endStrictRingHom k) _ f).2
  have hPhase (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :=
    isInfiniteFourierStationaryPhase_of_chart_inputs ℓ hA ψ hψ K S hS
  refine ⟨?_, S, hS, hPhase⟩
  intro K hK
  have hTarget := isZero_infiniteFourierTargetStalkCohomology ℓ ψ hψ K hK
  exact ⟨hTarget, fun x hx n hn ↦ isZero_infiniteFourierChartStalkCohomology_of_stationaryPhase
    ℓ ψ S K (hPhase K) n (hTarget n hn) x hx⟩

end Langlands.Henniart.Laumon
