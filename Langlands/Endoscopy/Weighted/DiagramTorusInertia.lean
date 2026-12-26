import Langlands.Endoscopy.Weighted.DiagramStarInertia
import Langlands.Endoscopy.Weighted.ShiftedCompactCharacter
import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.GroupScheme.Torus.FixedFieldSplitting
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof

/-! # Detecting barred inertia by the splitting of the first torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie RationalLie LocalGalois LocalGalois.Separable
open scoped _root_.CategoryTheory.MonObj TensorProduct ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]
namespace DiagramPinned
variable (m : DiagramPinned F (SeparableClosure F))

/-- The field cut out by the ordinary action on the pinned torus. -/
def torusField : IntermediateField F (SeparableClosure F) :=
  IntermediateField.fixedField m.pin.galoisAction.ker

theorem galois_eq_one_of_split (E : IntermediateField F (SeparableClosure F))
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj m.pin.torus).toGrp)
    (σ : Gal(SeparableClosure F/F)) (hσ : σ ∈ E.fixingSubgroup) : m.pin.galoisAction σ = 1 := by
  apply RootPairing.Equiv.weightHom_injective m.pin.rootDatum
  apply LinearEquiv.ext
  intro χ
  exact (StarActionIndependence.galoisAction_weightMap_apply m.pin σ χ).trans
    (WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup m.pin.torus E hs hσ χ)

theorem open_kernel : IsOpen (m.pin.galoisAction.ker : Set Gal(SeparableClosure F/F)) := by
  obtain ⟨E, hfin, hgal, hs⟩ := Geometry.Building.exists_finiteGaloisSplittingField_inside
    (SeparableClosure F) m.pin.torus.toGrp
    ⟨SeparableClosure F, inferInstance, inferInstance, m.pin.isSplitTorus⟩
  exact Subgroup.isOpen_mono (fun σ hσ => m.galois_eq_one_of_split E hs σ hσ)
    E.fixingSubgroup_isOpen

theorem fixing_torusField : m.torusField.fixingSubgroup = m.pin.galoisAction.ker :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨m.pin.galoisAction.ker, m.pin.galoisAction.ker.isClosed_of_isOpen m.open_kernel⟩

instance : FiniteDimensional F m.torusField := by
  apply (InfiniteGalois.isOpen_iff_finite m.torusField).mp
  rw [m.fixing_torusField]
  exact m.open_kernel

instance : IsGalois F m.torusField := IsGalois.of_fixedField_normal_subgroup m.pin.galoisAction.ker

theorem splits_torusField : IsSplitTorus ((CommGroupScheme.baseChange
    (algebraBaseMap F m.torusField)).obj m.pin.torus).toGrp := by
  apply isSplitTorus_of_fixingSubgroup m.pin.torus
    ⟨SeparableClosure F, inferInstance, inferInstance, m.pin.isSplitTorus⟩ m.torusField
  rw [m.fixing_torusField]
  intro σ hσ χ
  rw [← StarActionIndependence.galoisAction_weightMap_apply, MonoidHom.mem_ker.mp hσ]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

abbrev UnramifiedTorus : Prop := IsSplitTorus ((CommGroupScheme.baseChange
    (algebraBaseMap F (inertiaFixedField F))).obj m.pin.torus).toGrp

theorem inertia_star (hs : m.UnramifiedTorus) (σ : Gal(SeparableClosure F/F))
    (hσ : σ ∈ separableInertia F) : (pinningStar m.pin σ).val = 1 := by
  rw [← fixingSubgroup_inertiaFixedField] at hσ
  have hg := m.galois_eq_one_of_split _ hs σ hσ
  change (m.pin.toSplitPinning.basedRootDatumProjection (m.pin.galoisAction σ)).val = _
  rw [hg, map_one]
  rfl

theorem unramified_iff (hc : m.RationalChamber) : m.UnramifiedTorus ↔
    ∀ σ ∈ separableInertia F, (pinningStar m.pin σ).val = 1 := by
  refine ⟨m.inertia_star, fun h => ?_⟩
  have he : m.torusField ≤ inertiaFixedField F := by
    intro x hx
    apply (mem_inertiaFixedField_iff F x).mpr
    intro σ hσ
    exact (IntermediateField.mem_fixedField_iff _ _).mp hx σ
      (MonoidHom.mem_ker.mpr ((hc σ).trans (h σ hσ)))
  exact WeilProductRestriction.isSplitTorus_of_le he m.splits_torusField

end DiagramPinned

namespace ShiftedClass
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (B : ShiftedClass M X)

omit [CharZero F] in
/-- The centre of the barred ambient group injects into that of the shifted Levi. -/
theorem center_inertia (hs : B.n.UnramifiedTorus) (σ : Gal(SeparableClosure F/F))
    (hσ : σ ∈ separableInertia F) (y : DiagramCenter ℚ B.g.datum) : B.g.centralStar σ y = y := by
  have hi : Function.Injective B.D.center := by
    intro u v huv
    apply Subtype.ext
    apply B.D.inner.injective
    rw [← B.D.central, ← B.D.central, huv]
  apply DiagramCentersProof.baseChange_injective ℚ B.D.center hi
  exact (DiagramLieCoverLattice.baseChange_comm (f := B.D.center)
    (g := diagramCenterAction B.g.datum (pinningStar B.g.pin σ).val)
    (h := diagramCenterAction B.n.datum (pinningStar B.n.pin σ).val)
    (k := B.D.center) (B.D.star σ) y).trans
      (B.n.centralStar_eq_id σ (B.n.inertia_star hs σ hσ) _)

variable {B} (P : B.PinnedChart T₀)

/-- For a rational source chamber and an unramified shifted torus,
barred ramification is exactly failure of unramified splitting at the source. -/
theorem PinnedChart.barredInertia_iff (O : LocalField.TopologicalData F P.L)
    (hc : B.m.RationalChamber) (hs : B.n.UnramifiedTorus) :
    P.target.J.barredInertia O ≠ 1 ↔ ¬ B.m.UnramifiedTorus := by
  rw [P.ramified_iff, B.m.unramified_iff hc]
  constructor
  · rintro ⟨σ, hσ, hn⟩ h
    exact hn ((B.L.star_eq_one_iff σ).mp (h σ hσ)).1
  · intro h
    by_contra! he
    exact h fun σ hσ => (B.L.star_eq_one_iff σ).mpr ⟨he σ hσ, B.center_inertia hs σ hσ⟩

end ShiftedClass
end Langlands.Endoscopy.Weighted
