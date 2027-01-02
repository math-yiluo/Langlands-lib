import Langlands.Stabilization.Ordinary.Spectral.HeightWeights
import Langlands.Stabilization.Ordinary.Spectral.CosetIntegrals

/-! The quotient of the joint height space by the closure of central shifts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6200

open AlgebraicGeometry CategoryTheory MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct.CentralHeights

open CentralDatum.Level MeasuredSection
attribute [local instance] Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

/-- The closed normal subgroup invisible to central-invariant joint height weights. -/
def kernel := (subgroup L ⊔ L.centre).topologicalClosure

theorem closed : IsClosed (kernel L : Set L.Domain) := Subgroup.isClosed_topologicalClosure _

theorem normal : (kernel L).Normal := by
  have : L.centre.Normal := Subgroup.normal_of_le_center L.centre_le
  exact Subgroup.is_normal_topologicalClosure _

theorem le : subgroup L ≤ kernel L := le_sup_left.trans (Subgroup.le_topologicalClosure _)

theorem centre_le : L.centre ≤ kernel L := le_sup_right.trans (Subgroup.le_topologicalClosure _)

/-- Right invariance suffices for both conditions defining a height weight. -/
def weight (w : C(L.Domain, ℂ)) (h : ∀ g (n : kernel L), w (g * n.val) = w g) : HeightWeight L where
  value := w
  fibre g g' he := by
    have hn : g⁻¹ * g' ∈ kernel L := le L (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel])
    simpa using (h g ⟨g⁻¹ * g',hn⟩).symm
  central z g := by
    rw [← Subgroup.mem_center_iff.mp (L.centre_le z.property) g]
    exact h g ⟨_,centre_le L z.property⟩

theorem invariant (w : HeightWeight L) (g : L.Domain) (n : kernel L) :
    w.value (g * n.val) = w.value g := by
  have : IsClosed {u | w.value (g * u) = w.value g} :=
    isClosed_eq (w.value.continuous.comp (continuous_const.mul continuous_id)) continuous_const
  refine closure_minimal (s := (↑(subgroup L ⊔ L.centre) : Set L.Domain)) ?_ this n.property
  intro u hu
  obtain ⟨k,hk,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu
  change w.value (g * (k * z)) = w.value g
  rw [← mul_assoc,Subgroup.mem_center_iff.mp (L.centre_le hz) (g * k),w.central ⟨z,hz⟩]
  exact w.fibre _ _ (by rw [map_mul,show joint L k = 1 from hk,mul_one])

abbrev innerKernel := (subgroup L).subgroupOf (kernel L)
abbrev Shifts := LeftQuotient (innerKernel L)
abbrev Quotient := LeftQuotient (kernel L)

/-- Local kernel coordinates expressed inside the larger subgroup. -/
def innerCoordinates : (∀ v, localKernel L v) ≃ₜ* innerKernel L :=
  (coordinates L).trans
    { toMulEquiv := (Subgroup.subgroupOfEquivOfLe (le L)).symm
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

variable [LocallyOfFiniteType G.X.hom]
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]
    (m : L.Measures) (dn : Measure (kernel L)) [dn.IsHaarMeasure]

open private countable from Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
attribute [local instance] countable normal

def innerMeasure := (Measure.pi dy).map (innerCoordinates L)

theorem haar_inner : (innerMeasure L dy).IsHaarMeasure := by
  have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
  exact (innerCoordinates L).isHaarMeasure_map (Measure.pi dy)

variable [MeasurableSpace (Shifts L)] [MeasurableSpace (Quotient L)]

/-- Two measured decompositions, one for the joint kernel inside the enlarged
subgroup and the other for that subgroup inside the level domain. -/
structure Stages where
  shifts : MeasuredSection (innerKernel L) dn (innerMeasure L dy)
  heights : MeasuredSection (kernel L) m.dg dn

attribute [local instance] haar_inner

theorem exists_stages [BorelSpace (Shifts L)] [BorelSpace (Quotient L)]
    (hG : IsConnectedReductive G) : Nonempty (Stages L dy m dn) := by
  have := m.lc
  have := KernelRank.inversion m hG
  have : m.dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self m.dg]
    infer_instance
  have : LocallyCompactSpace (kernel L) := (closed L).locallyCompactSpace
  have : SecondCountableTopology (kernel L) := TopologicalSpace.Subtype.secondCountableTopology _
  have := isMulRightInvariant_closedNormalSubgroup (kernel L) (closed L) m.dg dn
  have hk : IsClosed (innerKernel L : Set (kernel L)) :=
    (closed_subgroup L).preimage continuous_subtype_val
  obtain ⟨I⟩ := MeasuredSection.exists_of_normal (innerKernel L) dn (innerMeasure L dy) hk
  obtain ⟨O⟩ := MeasuredSection.exists_of_normal (kernel L) m.dg dn (closed L)
  exact ⟨⟨I,O⟩⟩

variable {L dy m dn} (W : Stages L dy m dn)

/-- Integrate a scalar density on each original joint fibre, and then over
the remaining shifts. The resulting integral uses precisely `dn`. -/
theorem Stages.iterate (a : C_c(L.Domain, ℂ)) (g : L.Domain) :
    let t := fun x => ∫ u, a u ∂fibreMeasure L dy (g * (W.shifts.sectionAt x).val)
    Integrable t W.shifts.base ∧ (∫ x, t x ∂W.shifts.base) = cosetIntegral (kernel L) dn a g := by
  have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
  have : ∀ v, SigmaFinite (dy v) := fun v => by infer_instance
  have : SigmaFinite (innerMeasure L dy) :=
    (innerCoordinates L).toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have hc : Topology.IsClosedEmbedding (fun n : kernel L => g * n.val) :=
    (Homeomorph.mulLeft g).isClosedEmbedding.comp (closed L).isClosedEmbedding_subtypeVal
  have hi : Integrable (fun n : kernel L => a (g * n.val)) dn :=
    (a.continuous.comp hc.continuous).integrable_of_hasCompactSupport
      (a.hasCompactSupport.comp_isClosedEmbedding hc)
  have he (n : kernel L) : (∫ u, a u ∂fibreMeasure L dy (g * n.val)) =
      ∫ h : innerKernel L, a (g * (n * h.val).val) ∂innerMeasure L dy := by
    unfold fibreMeasure innerMeasure
    have ht : Continuous (fun h : innerKernel L => a (g * (n * h.val).val)) :=
      a.continuous.comp (hc.continuous.comp (continuous_const.mul continuous_subtype_val))
    refine Eq.trans (integral_map (closed_translate L (g * n.val)).continuous.measurable.aemeasurable
        a.continuous.aestronglyMeasurable) (Eq.trans ?_
      (integral_map (innerCoordinates L).continuous.measurable.aemeasurable
        ht.aestronglyMeasurable).symm)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact congrArg a (mul_assoc g n.val (coordinates L y).val)
  simp only [he]
  exact W.shifts.decompose hi

end Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct.CentralHeights

#check Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct.CentralHeights.Stages
