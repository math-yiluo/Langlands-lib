import Langlands.Endoscopy.Weighted.DiagonalNodeTwists

/-! # Fine trace sums indexed by additive characters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open CentralProjection ToralMonodromy Multiplicative
open scoped ValuativeRel Classical
open EndoscopicLifts
attribute [local instance] CorootSystem.ellipticFintype

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

namespace ToralMonodromy

theorem asAddChar_injective {Y : Type*} [AddCommGroup Y] :
    Function.Injective (asAddChar (Y := Y)) := by
  intro χ ψ h
  ext y
  exact DFunLike.congr_fun h (toAdd y)

theorem character_inv_inj {Y : Type*} [AddCommGroup Y] {χ ψ : Multiplicative Y →* ℂˣ} :
    χ⁻¹ = ψ⁻¹ ↔ χ = ψ := by
  refine ⟨fun h => MonoidHom.ext fun y => ?_, fun h => congrArg Inv.inv h⟩
  have h' := DFunLike.congr_fun h y
  rw [MonoidHom.inv_apply, MonoidHom.inv_apply] at h'
  exact inv_injective h'

end ToralMonodromy

variable {D : BasedDatum}

namespace RootInduction.DiagonalModel.FiniteLift
universe u v
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)

theorem coarseCharacter_injective : Function.Injective (U.coarseCharacter H L) := by
  intro z t h
  apply (U.twistEquiv H L).injective
  unfold coarseCharacter at h
  rw [asAddChar_injective.eq_iff, mul_right_inj, character_inv_inj] at h
  exact Subtype.ext h

theorem refinedCharacter_eq_iff (s : (H.traceRefinement L).Fine)
    (z : (U.traceCenters H L).Twist) :
    U.refinedCharacter H L (H.traceRefinement L) s = U.coarseCharacter H L z ↔
      U.twistCharacter H L (H.traceRefinement L) s = (U.twistEquiv H L z).val := by
  unfold refinedCharacter coarseCharacter
  rw [asAddChar_injective.eq_iff, mul_right_inj, character_inv_inj]

/-- Fine trace mass in a prescribed additive character of the degree kernel. -/
def characterTrace (q d : ℕ) (f : (H.traceRefinement L).Fine → ℂ)
    (ψ : AddChar (LinearMap.ker U.globalDegree) ℂ) : ℂ :=
  ∑ s : {s : (H.traceRefinement L).Fine // U.refinedCharacter H L (H.traceRefinement L) s = ψ},
    (q : ℂ) ^ (d * ((C.roots L).ncard - (H.coset.node L s.val.1.val).val.ncard)) * f s.val

theorem characterTrace_coarse (q d : ℕ) (f : (H.traceRefinement L).Fine → ℂ)
    (z : (U.traceCenters H L).Twist) :
    U.characterTrace H L q d f (U.coarseCharacter H L z) = U.twistSum H L z q d f := by
  unfold characterTrace twistSum
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun s => U.refinedCharacter_eq_iff H L s z)
    _ _ fun _ => rfl

theorem nodeCharacter_injective : Function.Injective U.nodeCharacter := by
  intro z t h
  apply U.nodeTwistEquiv.injective
  unfold nodeCharacter at h
  rw [asAddChar_injective.eq_iff, character_inv_inj] at h
  exact Subtype.ext h

variable (q d : ℕ) (f : Node S → ℂ) (c : ℂ) (hc : c ≠ 0)
local notation "A" => U.sharedTraces H L q d f c hc
variable (P : Node S) (hp : (U.sharedTraces H L q d f c hc).Eligible P)

/-- Inverse character of the twist attached to a refined parameter at an induced node. -/
def nodeRefinedCharacter (s : ((A).nodeRefinement P hp).Fine) :
    AddChar (LinearMap.ker U.globalDegree) ℂ :=
  asAddChar (U.nodeIndexCharacter H L q d f c hc P hp s)⁻¹

theorem nodeRefinedCharacter_eq_iff (s : ((A).nodeRefinement P hp).Fine) (z : U.NodeTwist) :
    U.nodeRefinedCharacter H L q d f c hc P hp s = U.nodeCharacter z ↔
      U.nodeIndexCharacter H L q d f c hc P hp s = (U.nodeTwistEquiv z).val := by
  unfold nodeRefinedCharacter nodeCharacter
  rw [asAddChar_injective.eq_iff, character_inv_inj]

/-- Fine trace mass in a prescribed additive character at an eligible induced node. -/
def nodeCharacterTrace (ψ : AddChar (LinearMap.ker U.globalDegree) ℂ) : ℂ :=
  ∑ s : {s : ((A).nodeRefinement P hp).Fine //
        U.nodeRefinedCharacter H L q d f c hc P hp s = ψ},
    (q : ℂ) ^ (d * (P.val.ncard - ((originalSystem D ρ).child P s.val.1.val).val.ncard)) *
      f ((originalSystem D ρ).child P s.val.1.val)

theorem nodeCharacterTrace_node (z : U.NodeTwist) :
    U.nodeCharacterTrace H L q d f c hc P hp (U.nodeCharacter z) =
      U.nodeTwistSum H L q d f c hc P hp z := by
  unfold nodeCharacterTrace nodeTwistSum
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun s =>
    U.nodeRefinedCharacter_eq_iff H L q d f c hc P hp s z) _ _ fun _ => rfl

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
