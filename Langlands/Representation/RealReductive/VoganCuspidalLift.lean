import Langlands.Representation.RealReductive.VoganNormalizedPull
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.HilbertRepresentationTransport
import Langlands.Representation.RealReductive.FullLeviRefinement
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence

/-! # Transport of the cuspidal derived presentation across Hilbert universes -/

noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open private uliftInnerProductSpace from
  Langlands.Representation.RealReductive.HilbertRepresentationTransport
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section
variable (R) {σ : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{v,z} G}
  (e : σ.Space ≃ₗᵢ[ℂ] τ.Space) (he : ∀ g x, e (σ.action g x) = τ.action g (e x))

/-- An isometric intertwiner restricts to the canonical pair modules. -/
def hilbertPairEquiv : (hilbertPairModule R σ).Space ≃ₗ[ℂ] (hilbertPairModule R τ).Space :=
  FrechetRepresentation.harishChandraSpaceEquivOfIntertwining R
    (π₁ := σ.toFrechet) (π₂ := τ.toFrechet) e.toContinuousLinearEquiv he

theorem hilbertPairEquiv_intertwines : (hilbertPairModule R σ).Intertwines (hilbertPairModule R τ)
    (hilbertPairEquiv R e he).toLinearMap := by
  exact ⟨fun k x => Subtype.ext (he k x.val),
    harishChandraSpaceMap_lie R (π₁ := σ) (π₂ := τ) e.toLinearIsometry.toContinuousLinearMap he
      (isHarishChandraModuleOf_harishChandra R σ.toFrechet)
      (isHarishChandraModuleOf_harishChandra R τ.toFrechet)⟩

include he in
theorem hilbertPairModule_equivalent : (hilbertPairModule R σ).IsEquivalent (hilbertPairModule R τ) :=
  ⟨hilbertPairEquiv R e he, hilbertPairEquiv_intertwines R e he⟩

end

theorem RealReductiveGroup.IsHarishChandraModel.equivalent_hilbertPairModule
    {σ : HilbertRepresentation.{v,w} G} {X : ModuleRep.{v,u,z} R.harishChandraPair}
    (h : R.IsHarishChandraModel σ.toFrechet X) : X.IsEquivalent (hilbertPairModule R σ) := by
  obtain ⟨ρ,d,hd,he⟩ := h
  have hc := isHarishChandraModuleOf_harishChandra R σ.toFrechet
  refine he.trans ⟨LinearEquiv.refl ℂ _, ?_, ?_⟩
  · intro k x
    exact Subtype.ext ((hd.1 k x).trans (hc.1 k x).symm)
  · intro Y x
    exact LinearMap.congr_fun (DFunLike.congr_fun (hd.lieAction_eq hc) Y) x

namespace ParabolicPair
variable (P : ParabolicPair R) (ν : P.ComplexDual)

theorem hilbertPairModule_normalized_equivalent
    {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
    {τ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup}
    (e : σ.Space ≃ₗᵢ[ℂ] τ.Space) (he : ∀ g x, e (σ.action g x) = τ.action g (e x)) :
    (hilbertPairModule R (P.normalizedInduction σ ν)).IsEquivalent
      (hilbertPairModule R (P.normalizedInduction τ ν)) :=
  hilbertPairModule_equivalent R (P.normalizedInductionCoeffEquiv ν e he)
    (P.normalizedInductionCoeffEquiv_intertwines ν e he)

/-- A zero Levi standard module may be given in any universe. The derived
presentation uses the universe containing the group, algebra and Hilbert space. -/
theorem cuspidal_derived_of_model (Q : VoganThetaParabolic P.zeroLevi)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (ha : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    {W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair}
    {X : ModuleRep.{v,u,z} P.zeroLevi.harishChandraPair}
    (hx : P.zeroLevi.IsHarishChandraModel σ.toFrechet X) (h : Q.IsStandardInduction W X) :
    IsDerivedRightAdjointValue (P.cuspidalMap Q) Q.degree (P.cuspidalInput ν Q W)
      (hilbertPairModule R (P.normalizedInduction σ ν)) := by
  let := uliftInnerProductSpace.{w,max u v} σ.Space
  let L : σ.Space ≃ₗᵢ[ℂ] ULift.{max u v} σ.Space := (LinearIsometryEquiv.ulift ℂ σ.Space).symm
  let τ := σ.transport L
  have ha' : IsAdmissibleLC τ.action P.zeroLevi.maximalCompact :=
    isAdmissible_of_linearIsometry (π := τ.action) (π' := σ.action)
      (σ.transportEquiv L).symm.toLinearIsometry (σ.transportEquiv_symm_intertwines L) ha
  have he : X.IsEquivalent (hilbertPairModule P.zeroLevi τ) :=
    (hx.equivalent_hilbertPairModule (σ := σ)).trans
      (hilbertPairModule_equivalent P.zeroLevi (σ := σ) (τ := τ)
        (σ.transportEquiv L) (σ.transportEquiv_intertwines L))
  have hd := cuspidal_derived.{u,v,w} P ν Q τ ha' (h.of_equivalent he)
  exact hd.of_equivalent (P.hilbertPairModule_normalized_equivalent ν (σ := τ) (τ := σ)
    (σ.transportEquiv L).symm (σ.transportEquiv_symm_intertwines L))

end ParabolicPair
end Langlands.RealReductive
