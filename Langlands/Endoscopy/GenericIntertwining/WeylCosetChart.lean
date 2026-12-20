import Langlands.Endoscopy.GenericIntertwining.CosetSection
import Langlands.Endoscopy.GenericIntertwining.WeylProductChart
import Langlands.Topology.Nonarchimedean.Subgroup
import Langlands.Representation.Intertwining.PQCompositionHaarReduction

/-! # Product charts from intersections of radicals -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory QuotientIntegration _root_.Topology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
    {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}

/-- Part of the middle radical carried into the final radical. -/
def Lift.overlap (b : Lift E F) : Subgroup E.N :=
  (F.N.comap (MulAut.conj b.rep).toMonoidHom).subgroupOf E.N

/-- The first kernel times the overlap is the whole middle radical. -/
def Lift.FactorsThrough (a : Lift D E) (b : Lift E F) : Prop :=
  ∀ n : E.N, ∃ k ∈ a.kernel, ∃ u ∈ b.overlap, n = k * u

theorem Lift.FactorsThrough.surjective (h : a.FactorsThrough b) :
    Function.Surjective (fun n : b.overlap => leftQuotientMap a.kernel (n : E.N)) := by
  intro x
  induction x using Quotient.inductionOn with
  | h n =>
    obtain ⟨k, hk, z, hz, rfl⟩ := h n
    refine ⟨⟨z, hz⟩, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    change k * z * z⁻¹ ∈ a.kernel
    rwa [mul_inv_cancel_right]

variable [NonarchimedeanGroup G]

theorem Lift.kernel_closed (a : Lift D E) : IsClosed (a.kernel : Set E.N) :=
  D.closed.preimage
    (show Continuous (fun g : E.N => a.rep⁻¹ * (g : G) * (a.rep⁻¹)⁻¹) by fun_prop)

theorem Lift.overlap_closed (b : Lift E F) : IsClosed (b.overlap : Set E.N) :=
  F.closed.preimage
    (show Continuous (fun g : E.N => b.rep * (g : G) * b.rep⁻¹) by fun_prop)

namespace WeylProductCoordinates

/-- Subgroup in the first coordinate selected by the open subgroup in the target. -/
def overlapSubgroup (b : Lift E F) (K : OpenSubgroup G) : OpenSubgroup b.overlap :=
  K.comap ((MulAut.conj b.rep).toMonoidHom.comp (E.N.subtype.comp b.overlap.subtype))
    (show Continuous (fun n : b.overlap => b.rep * ((n : E.N) : G) * b.rep⁻¹) by fun_prop)

/-- Project the part of the overlap whose conjugate belongs to `K`. -/
def firstPatch (a : Lift D E) (b : Lift E F) (K : OpenSubgroup G) : Set a.domain :=
  (fun n : b.overlap => leftQuotientMap a.kernel (n : E.N)) '' (overlapSubgroup b K : Set b.overlap)

variable [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Choose both sections continuously, respecting the given open subgroup.
No compactness assumption on the second representative is needed. -/
theorem exists_sections (hf : a.FactorsThrough b) (K : OpenSubgroup G) :
    IsOpen (firstPatch a b K) ∧ ∃ c : WeylProductCoordinates a b,
      Continuous c.u ∧ Continuous c.v ∧
      (∀ x ∈ firstPatch a b K, b.rep * (c.u x : G) * b.rep⁻¹ ∈ K) ∧
      (∀ y ∈ patch b K.toSubgroup, (c.v y : G) ∈ K) := by
  let : LocallyCompactSpace E.N := E.closed.locallyCompactSpace
  let : LocallyCompactSpace F.N := F.closed.locallyCompactSpace
  let : LocallyCompactSpace b.overlap := b.overlap_closed.locallyCompactSpace
  let : SecondCountableTopology E.N := TopologicalSpace.Subtype.secondCountableTopology (E.N : Set G)
  let : SecondCountableTopology F.N := TopologicalSpace.Subtype.secondCountableTopology (F.N : Set G)
  let : SecondCountableTopology b.overlap :=
    TopologicalSpace.Subtype.secondCountableTopology (b.overlap : Set E.N)
  let : SigmaCompactSpace b.overlap := sigmaCompactSpace_of_locallyCompact_secondCountable
  let : T2Space a.domain := leftQuotient_t2Space a.kernel a.kernel_closed
  let : T2Space b.domain := leftQuotient_t2Space b.kernel b.kernel_closed
  have hq := cosetProjection_restrict a.kernel b.overlap a.kernel_closed hf.surjective
  have hv : CosetProjection (leftQuotientMap b.kernel) := by
    have h := leftQuotient_isOpenQuotientMap b.kernel
    exact ⟨h.continuous, h.isOpenMap, h.surjective, fun he g => congrArg (rightTranslate b.kernel g) he⟩
  obtain ⟨u, hu, hsu, hKu⟩ := hq.exists_section (overlapSubgroup b K)
  obtain ⟨v, hv, hsv, hKv⟩ := hv.exists_section (K.comap F.N.subtype continuous_subtype_val)
  refine ⟨hq.isOpenMap _ (overlapSubgroup b K).isOpen,
    ⟨fun x => u x, v, hsu, hsv, fun x y => F.N.mul_mem (u x).property (v y).property⟩,
    continuous_subtype_val.comp hu, hv, ?_, ?_⟩
  · exact hKu
  · exact hKv

variable (c : WeylProductCoordinates a b) (p : LiftProduct a b w)

include p in
omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem image_firstPatch (K : OpenSubgroup G)
    (hKu : ∀ x ∈ firstPatch a b K, b.rep * (c.u x : G) * b.rep⁻¹ ∈ K)
    (hKv : ∀ y ∈ patch b K.toSubgroup, (c.v y : G) ∈ K) :
    c.chart w '' (firstPatch a b K ×ˢ patch b K.toSubgroup) = patch w K.toSubgroup := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    exact ⟨⟨_, c.mem x y⟩, K.mul_mem (hKu x hx) (hKv y hy), rfl⟩
  · rintro _ ⟨n, hn, rfl⟩
    have hy : (Quotient.mk _ n : b.domain) ∈ patch b K.toSubgroup := ⟨n, hn, rfl⟩
    have he : b.rep * (c.firstRep n : G) * b.rep⁻¹ =
        (n : G) * (c.v (Quotient.mk _ n) : G)⁻¹ := by
      exact (eq_mul_inv_iff_mul_eq).mpr (c.firstRep_spec n)
    have hx : c.firstRep n ∈ b.overlap := by
      change b.rep * (c.firstRep n : G) * b.rep⁻¹ ∈ F.N
      rw [he]
      exact F.N.mul_mem n.property (F.N.inv_mem (c.v _).property)
    have hk : (⟨c.firstRep n, hx⟩ : b.overlap) ∈ overlapSubgroup b K := by
      change b.rep * (c.firstRep n : G) * b.rep⁻¹ ∈ K
      rw [he]
      exact K.mul_mem hn (K.inv_mem (hKv _ hy))
    exact ⟨c.pair n, ⟨⟨_, hk, rfl⟩, hy⟩, c.chart_pair p n⟩

end WeylProductCoordinates

open WeylProductCoordinates

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace b.domain] [BorelSpace b.domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- The geometric hypotheses and one finite, nonzero volume computation suffice
for the product of the three prescribed quotient measures. -/
theorem LiftProduct.exists_measurePreserving (p : LiftProduct a b w)
    (hf : a.FactorsThrough b) (hle : w.kernel ≤ b.kernel)
    (hF : Jacquet.Localization.IsLimitOfCompactSubgroups F.N)
    (μ : Measure a.domain) (ν : Measure b.domain) (ξ : Measure w.domain)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ξ]
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ)
    (hν : ∀ g : F.N, MeasurePreserving (rightTranslate b.kernel g) ν ν)
    (hξ : ∀ g : F.N, MeasurePreserving (rightTranslate w.kernel g) ξ ξ)
    (K : OpenSubgroup G) (h₀ : ξ (patch w K.toSubgroup) ≠ 0)
    (hfin : ξ (patch w K.toSubgroup) ≠ ⊤)
    (hvol : ξ (patch w K.toSubgroup) = μ (firstPatch a b K) * ν (patch b K.toSubgroup)) :
    ∃ c : WeylProductCoordinates a b, Continuous c.u ∧ Continuous c.v ∧
      MeasurePreserving (c.chart w) (μ.prod ν) ξ := by
  let : LocallyCompactSpace E.N := E.closed.locallyCompactSpace
  let : LocallyCompactSpace F.N := F.closed.locallyCompactSpace
  let : SecondCountableTopology E.N := TopologicalSpace.Subtype.secondCountableTopology (E.N : Set G)
  let : SecondCountableTopology F.N := TopologicalSpace.Subtype.secondCountableTopology (F.N : Set G)
  let : SecondCountableTopology w.kernel :=
    TopologicalSpace.Subtype.secondCountableTopology (w.kernel : Set F.N)
  let : LocallyCompactSpace w.kernel := w.kernel_closed.locallyCompactSpace
  let : MeasurableSpace F.N := borel F.N
  let : BorelSpace F.N := ⟨rfl⟩
  let κ := (Measure.haar : Measure w.kernel)
  have hκ : κ.IsMulRightInvariant := by
    apply Aubert.General.RepresentedParabolic.isMulRightInvariant_of_forall_isCompact_subgroup
    intro C hC
    obtain ⟨U, hU, hsub⟩ := hF (Subtype.val '' C) (hC.image continuous_subtype_val)
    exact ⟨U.comap w.kernel.subtype, w.kernel_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hU,
      fun x hx => hsub ⟨x, hx, rfl⟩⟩
  let : SecondCountableTopology a.domain := (leftQuotient_isOpenQuotientMap a.kernel).secondCountableTopology
  let : SecondCountableTopology b.domain := (leftQuotient_isOpenQuotientMap b.kernel).secondCountableTopology
  let : SecondCountableTopology w.domain := (leftQuotient_isOpenQuotientMap w.kernel).secondCountableTopology
  let : LocallyCompactSpace a.domain := leftQuotient_locallyCompactSpace a.kernel
  let : LocallyCompactSpace b.domain := leftQuotient_locallyCompactSpace b.kernel
  let : LocallyCompactSpace w.domain := leftQuotient_locallyCompactSpace w.kernel
  let : T2Space a.domain := leftQuotient_t2Space a.kernel a.kernel_closed
  let : T2Space b.domain := leftQuotient_t2Space b.kernel b.kernel_closed
  let : T2Space w.domain := leftQuotient_t2Space w.kernel w.kernel_closed
  obtain ⟨hA, c, hu, hv, hKu, hKv⟩ := exists_sections hf K
  refine ⟨c, hu, hv, c.measurePreserving_of_box p hle μ ν κ ξ hu hv hμ hν hξ _ _
    hA.measurableSet (patch_open b K.toSubgroup K.isOpen).measurableSet
    (hvol ▸ h₀) (hvol ▸ hfin) ?_⟩
  rw [c.image_firstPatch p K hKu hKv, hvol]

end Langlands.Endoscopy.GenericIntertwining
