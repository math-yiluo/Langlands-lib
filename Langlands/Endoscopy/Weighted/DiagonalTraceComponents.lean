import Langlands.Endoscopy.Weighted.DiagonalTraceFibres

/-! # The component of a refined elliptic trace parameter -/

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

local notation "δ" => U.lift.descent.datumAction

/-- Inverse character of a fixed dual point on the degree kernel. -/
def componentCharacter (t : (originalSystem D (δ)).fixed) : AddChar (LinearMap.ker U.globalDegree) ℂ :=
  asAddChar (U.fineCharacter t)⁻¹

theorem componentCharacter_surjective : Function.Surjective U.componentCharacter := by
  intro ψ
  let χ := (AddChar.toMonoidHomEquiv ψ).toHomUnits
  obtain ⟨t, ht⟩ := U.fineCharacter_surjective χ⁻¹
  refine ⟨t, ?_⟩
  unfold componentCharacter
  rw [ht]
  have hi : χ⁻¹⁻¹ = χ := by
    apply MonoidHom.ext
    intro y
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply]
    exact inv_inv _
  rw [hi]
  ext y
  rfl

theorem componentCharacter_eq_iff (t v : (originalSystem D (δ)).fixed) :
    U.componentCharacter t = U.componentCharacter v ↔
      (QuotientGroup.mk t.val : DualTorus D ⧸ U.neutral) = QuotientGroup.mk v.val := by
  unfold componentCharacter
  rw [asAddChar_injective.eq_iff, character_inv_inj, ← inv_mul_eq_one, ← map_inv,
    ← map_mul, ← MonoidHom.mem_ker, U.fineCharacter_ker]
  rw [QuotientGroup.eq]
  rfl

theorem componentCharacter_zeroProject (t : (originalSystem D (δ)).fixed) (y : LinearMap.ker (leviDegree σ M)) :
    U.componentCharacter t (U.zeroProject y) = (t.val⁻¹ (ofAdd y.val) : ℂ) := by
  change ((U.fineCharacter t)⁻¹ (ofAdd (U.zeroProject y)) : ℂ) = _
  rw [MonoidHom.inv_apply, U.fineCharacter_zeroProject, MonoidHom.inv_apply]

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)

private def subgroupProjection {T : Type*} [CommGroup T] {A B : Subgroup T} (h : A ≤ B) :
    (T ⧸ A) →* T ⧸ B := QuotientGroup.map A B (MonoidHom.id T) h

/-- Projection of a refined parameter to the quotient by the global neutral subgroup. -/
def traceComponent : (DualTorus D ⧸ (H.traceRefinement L).U) →* DualTorus D ⧸ U.neutral :=
  subgroupProjection (U.refinement_le H L)

theorem traceComponent_mk (t : DualTorus D) :
    U.traceComponent H L (QuotientGroup.mk t) = QuotientGroup.mk t := rfl

theorem refinedCharacter_component (s : (H.traceRefinement L).Fine) (t : (originalSystem D (δ)).fixed) :
    U.refinedCharacter H L (H.traceRefinement L) s = U.componentCharacter t ↔
      U.traceComponent H L s.2.val.val = QuotientGroup.mk t.val := by
  let z : (originalSystem D σ).center M := s.2.val.property.choose
  have hκ : R.κ ∈ (originalSystem D ρ).center S :=
    ⟨R.fixed, fun i hi => ((R.roots i).mp hi).2⟩
  let v : (originalSystem D (δ)).fixed := ⟨R.κ * z.val, U.center_le_global (Subgroup.mul_mem _ hκ (R.center_le z.property))⟩
  have hv : QuotientGroup.mk v.val = s.2.val.val := s.2.val.property.choose_spec
  have h : U.refinedCharacter H L (H.traceRefinement L) s = U.componentCharacter v := by
    ext x
    obtain ⟨y, rfl⟩ := U.zeroProject_surjective x
    rw [U.refinedCharacter_zeroProject H L _ s (U.refinement_le H L) v.val hv,
      U.componentCharacter_zeroProject]
  rw [h, U.componentCharacter_eq_iff, ← hv, U.traceComponent_mk]

variable (q d : ℕ) (f : Node S → ℂ) (c : ℂ) (hc : c ≠ 0)
local notation "A" => U.sharedTraces H L q d f c hc
variable (P : Node S) (hp : (U.sharedTraces H L q d f c hc).Eligible P)

theorem nodeRefinedCharacter_component (s : ((A).nodeRefinement P hp).Fine) (t : (originalSystem D (δ)).fixed) :
    U.nodeRefinedCharacter H L q d f c hc P hp s = U.componentCharacter t ↔
      U.traceComponent H L s.2.val.val = QuotientGroup.mk t.val := by
  let z : (originalSystem D ρ).center S := s.2.val.property.choose
  let v : (originalSystem D (δ)).fixed := Subgroup.inclusion U.center_le_global z
  have hv : (QuotientGroup.mk z.val : DualTorus D ⧸ (H.traceRefinement L).U) = s.2.val.val := by
    have h : (QuotientGroup.mk (1 * z.val) : DualTorus D ⧸ (H.traceRefinement L).U) =
        s.2.val.val := s.2.val.property.choose_spec
    have he : 1 * z.val = z.val := by
      exact one_mul z.val
    rwa [he] at h
  have hz : U.nodeIndexCharacter H L q d f c hc P hp s = U.fineCenter z := by
    apply (U.nodeIndexCharacter_eq_iff H L q d f c hc P hp s z).mpr
    refine ⟨1, ?_⟩
    have he : z.val * (1 : U.neutral).val = z.val := by
      exact mul_one z.val
    rw [he]
    exact hv
  have h : U.nodeRefinedCharacter H L q d f c hc P hp s = U.componentCharacter v := by
    unfold nodeRefinedCharacter
    rw [hz]
    rfl
  rw [h, U.componentCharacter_eq_iff, ← hv, U.traceComponent_mk]
  rfl

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
