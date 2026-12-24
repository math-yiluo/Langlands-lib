import Langlands.Endoscopy.Weighted.LocalTransverseHeights
import Langlands.Endoscopy.Weighted.AuxiliarySegment

/-! # Restriction of transverse and unit roots to induced systems -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie GMFamily
open scoped ValuativeRel
universe u v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {R : Node S}

theorem InducedDatum.index_opposite (B : InducedDatum ρ R) (j : B.H.I) :
    (B.index (B.H.datum.reflectionPerm j j)).val =
      D.datum.reflectionPerm (B.index j) (B.index j) := by
  apply D.datum.root.injective
  have hn : B.H.datum.root (B.H.datum.reflectionPerm j j) = -B.H.datum.root j :=
    B.H.datum.root_eq_neg_iff.mpr rfl
  rw [← B.root, hn, map_neg, B.root]
  exact (D.datum.root_eq_neg_iff.mpr rfl).symm

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "ordK" => LocalField.algebraicExtensionAddValuation F K

/-- Every root outside the indicated subsystem takes a unit value.
There is no condition on the roots of the subsystem itself. -/
def ToralPoint.UnitOutside (Z : ToralPoint D K) (S : Set D.I) : Prop :=
  ∀ j ∉ S, ordK (Z (D.datum.root j)) = 0

variable {F} {Z : ToralPoint D (SeparableClosure F)} {i : D.I}

theorem ToralPoint.UnitOutside.mono (hu : UnitOutside F Z S) (h : S ⊆ M) :
    UnitOutside F Z M :=
  fun j hj => hu j (fun h' => hj (h h'))

theorem ToralPoint.Transverse.mono (ht : Transverse F Z S i) (h : S ⊆ M) (hi : i ∉ M) :
    Transverse F Z M i :=
  ⟨hi, ht.simple, fun j hj => ht.unit j (fun h' => hj (h h'))⟩

namespace InducedDatum
variable (B : InducedDatum ρ R)

theorem restrict_unit (hu : ToralPoint.UnitOutside F Z S) :
    ToralPoint.UnitOutside F (Z.comp B.restrict.e.toLinearMap) B.T := by
  intro j hj
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
  exact hu _ (fun h => hj ((B.roots j).mpr h))

theorem restrict_transverse (ht : ToralPoint.Transverse F Z S i)
    (j : B.H.I) (hj : (B.index j).val = i) :
    ToralPoint.Transverse F (Z.comp B.restrict.e.toLinearMap) B.T j := by
  subst i
  refine ⟨fun h => ht.outside ((B.roots j).mp h), ?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
    exact ht.simple
  intro k hk hkj hkn
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
  refine ht.unit _ (fun h => hk ((B.roots k).mpr h)) ?_ ?_
  · exact fun h => hkj (B.index.injective (Subtype.ext h))
  · rw [← B.index_opposite]
    exact fun h => hkn (B.index.injective (Subtype.ext h))

theorem restrict_unit_of_absent (ht : ToralPoint.Transverse F Z S i) (hi : i ∉ R.val) :
    ToralPoint.UnitOutside F (Z.comp B.restrict.e.toLinearMap) B.T := by
  intro j hj
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
  refine ht.unit _ (fun h => hj ((B.roots j).mpr h)) (fun h => hi (h ▸ (B.index j).property)) ?_
  intro hn
  have he : (B.index (B.H.datum.reflectionPerm j j)).val = i := by
    rw [B.index_opposite]
    apply D.datum.root.injective
    have hneg (k : D.I) : D.datum.root (D.datum.reflectionPerm k k) = -D.datum.root k :=
      D.datum.root_eq_neg_iff.mpr rfl
    rw [hneg, hn, hneg, neg_neg]
  exact hi (he ▸ (B.index _).property)

end InducedDatum

variable [Finite Γ] {π : UnramifiedQuotient F Γ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {b : RegularParameter π ρ S} {m z : ℂ}

theorem LocalLieFamily.constantOfMass_of_unit {C : LocalLevi π ρ S} (U : LocalLieFamily C e)
    (h : C.Integral) (hd : LeviDirections ρ S) (he : InvariantFrame ρ e)
    (χ : LeviClasses (U.y b) → ℂ) (hz : toralOrbit S Z = b.val)
    (hu : ToralPoint.UnitOutside F Z S) (hm : (U.localBlock b χ).mass = m) :
    (U.leviBlock h hd he b χ).ConstantOfMass m :=
  ⟨U.constantHeights_of_unit h b χ (U.unitRatio_of_unit_roots h b hz hu), hm⟩

/-- In a restricted system only the total mass and, when the exceptional
pair survives, the value in its smallest Levi need to be identified. -/
theorem InducedDatum.segmentBlock_of_transverse (B : InducedDatum ρ R)
    (E : RootInduction ρ σ S M) (k : InvariantCut σ M) (he : InvariantFrame σ e)
    {C : LocalLevi π B.η B.T} (U : LocalLieFamily C (B.frame e))
    (h : C.Integral) (hd : LeviDirections B.η B.T)
    (χ : LeviClasses (U.y (B.restrict.map b)) → ℂ) (hz : toralOrbit S Z = b.val)
    (ht : ToralPoint.Transverse F Z S i)
    (hm : (U.localBlock (B.restrict.map b) χ).mass = m)
    (hv : ∀ j, (B.index j).val = i → U.rootLeviValue h (B.restrict.map b) χ j = z) :
    B.SegmentBlock (U.leviBlock h hd (B.invariant (he.twist E)) (B.restrict.map b) χ)
      i (k.corootPoint e i).val m z := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := B.index.surjective ⟨i, hi⟩
    have heq : (B.index j).val = i := congrArg Subtype.val hj
    refine ⟨C.invariantCut.corootPoint (B.frame e) j, ?_, ?_⟩
    · rw [B.corootPoint_val k C.invariantCut he E, heq]
    · rw [← hm, ← hv j heq]
      exact U.segment_of_transverse h hd _ _ χ (B.restrict.map_rep hz)
        (B.restrict_transverse ht j heq)
  · intro hi
    exact U.constantOfMass_of_unit h hd _ χ (B.restrict.map_rep hz)
      (B.restrict_unit_of_absent ht hi) hm

end Langlands.Endoscopy.Weighted
