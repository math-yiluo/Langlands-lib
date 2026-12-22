import Langlands.Endoscopy.GenericIntertwining.LevelHaar

/-! # Quotient normalization for rational Weyl operators -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory QuotientIntegration WeylProductCoordinates _root_.Topology

universe u v

namespace Lift

variable {G : Type u} [Group G] [TopologicalSpace G] {D E : Parabolic G}
    [NonarchimedeanGroup G] {a : Lift D E} [MeasurableSpace a.domain] [BorelSpace a.domain]

private theorem finite_on_translates (μ : Measure a.domain) (S : Set a.domain)
    (hs : IsOpen S) (h1 : leftQuotientMap a.kernel 1 ∈ S) (hfin : μ S ≠ ⊤)
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  induction x using Quotient.inductionOn with
  | h n =>
    let T := rightTranslate a.kernel n⁻¹
    have hn : T (Quotient.mk _ n) ∈ S := by
      change leftQuotientMap a.kernel (n * n⁻¹) ∈ S
      rwa [mul_inv_cancel]
    refine ⟨T ⁻¹' S, (hs.preimage T.continuous).mem_nhds hn, ?_⟩
    have he := Measure.map_apply (μ := μ) (hμ n⁻¹).measurable hs.measurableSet
    rw [(hμ _).map_eq] at he
    exact he ▸ (lt_top_iff_ne_top.mpr hfin)


variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- On a Weyl quotient, equality on one finite nonzero open neighborhood of
identity suffices for equality of invariant measures. -/
theorem measure_eq_of_mass (hE : Jacquet.Localization.IsLimitOfCompactSubgroups E.N)
    (μ ν : Measure a.domain)
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ)
    (hν : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) ν ν)
    (S : Set a.domain) (hs : IsOpen S) (h1 : leftQuotientMap a.kernel 1 ∈ S)
    (h₀ : μ S ≠ 0) (hfin : μ S ≠ ⊤) (hm : μ S = ν S) : μ = ν := by
  let : LocallyCompactSpace E.N := E.closed.locallyCompactSpace
  let : SecondCountableTopology E.N := TopologicalSpace.Subtype.secondCountableTopology (E.N : Set G)
  let : SecondCountableTopology a.kernel :=
    TopologicalSpace.Subtype.secondCountableTopology (a.kernel : Set E.N)
  let : LocallyCompactSpace a.kernel := a.kernel_closed.locallyCompactSpace
  let : MeasurableSpace E.N := borel E.N
  let : BorelSpace E.N := ⟨rfl⟩
  let κ := (Measure.haar : Measure a.kernel)
  have hκ : κ.IsMulRightInvariant := by
    apply Aubert.General.RepresentedParabolic.isMulRightInvariant_of_forall_isCompact_subgroup
    intro C hC
    obtain ⟨U, hU, hsub⟩ := hE (Subtype.val '' C) (hC.image continuous_subtype_val)
    exact ⟨U.comap a.kernel.subtype, a.kernel_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hU,
      fun x hx => hsub ⟨x, hx, rfl⟩⟩
  let : SecondCountableTopology a.domain := (leftQuotient_isOpenQuotientMap a.kernel).secondCountableTopology
  let : LocallyCompactSpace a.domain := leftQuotient_locallyCompactSpace a.kernel
  let : T2Space a.domain := leftQuotient_t2Space a.kernel a.kernel_closed
  have : IsLocallyFiniteMeasure μ := finite_on_translates μ S hs h1 hfin hμ
  have : IsLocallyFiniteMeasure ν := finite_on_translates ν S hs h1 (hm ▸ hfin) hν
  have hμ₀ : μ ≠ 0 := fun h => h₀ (by rw [h]; rfl)
  have hν₀ : ν ≠ 0 := fun h => h₀ (by rw [hm, h]; rfl)
  obtain ⟨r, _, he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient a.kernel a.kernel_closed κ
    ν μ hν₀ hμ₀ hν hμ
  have hr : ENNReal.ofReal r = 1 := by
    apply (ENNReal.mul_left_inj h₀ hfin).mp
    rw [one_mul]
    exact (congrArg (fun m : Measure a.domain => m S) he).symm.trans hm.symm
  exact ((by rw [hr, one_smul] : ENNReal.ofReal r • μ = μ).symm.trans he.symm)

end Lift

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
local instance quotientFieldCountable : SecondCountableTopology k :=
  Aubert.General.localField_secondCountableTopology k

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]

open CompactModel

/-- The invariant quotient measure has the prescribed mass on the image of
the target radical at the compact level. -/
def QuotientMass (a : Lift (datum χ) (datum ψ)) [MeasurableSpace a.domain]
    (K : OpenSubgroup Γ) (μ₀ : AdditiveHaarMeasure k) (ν₀ : Measure a.domain) : Prop :=
  (∀ g : (datum ψ).N, MeasurePreserving (rightTranslate a.kernel g) ν₀ ν₀) ∧
    ν₀ (patch a K.toSubgroup) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension a

namespace EntryChart

variable {μ₀ : AdditiveHaarMeasure k} {n : Root m → ℕ} {I : Finset (Root m)}
    (c : EntryChart (RootEntries.integral μ₀ n) I a K)
    [MeasurableSpace a.domain] [BorelSpace a.domain]

/-- Passing from the complement to the quotient keeps the full level mass. -/
theorem quotient_mass (L : Level i K) (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (hn : ∑ r ∈ I, n r = inversionDimension a) :
    QuotientMass a K μ₀ (a.quotientMeasure c.chart.measure) := by
  let d := c.coordinates.toComplement L hχ hψ
  have : c.chart.measure.IsHaarMeasure := c.chart.haar
  let _ := L.reductive.smooth
  have hc := closedComplement a (centralizer_eq L a hχ hψ)
  refine ⟨Lift.quotientMeasure_invariant hc (compact_containment L.reductive ψ) c.chart.measure, ?_⟩
  have h : Measurable (fun u : complement a => leftQuotientMap a.kernel (u : (datum ψ).N)) :=
    ((leftQuotient_isOpenQuotientMap a.kernel).continuous.comp continuous_subtype_val).measurable
  have he : (fun u : complement a => leftQuotientMap a.kernel (u : (datum ψ).N)) ⁻¹'
      patch a K.toSubgroup = inversionLevel a K := Set.ext fun u => d.mem_patch u
  rw [Lift.quotientMeasure, Measure.map_apply h (patch_open a K.toSubgroup K.isOpen).measurableSet, he]
  exact c.level_mass hn

/-- A normalized invariant quotient measure is forced by the scalar measure. -/
theorem quotient_eq (L : Level i K) (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (hn : ∑ r ∈ I, n r = inversionDimension a) (ν₀ : Measure a.domain)
    (hν₀ : QuotientMass a K μ₀ ν₀) : a.quotientMeasure c.chart.measure = ν₀ := by
  have h := c.quotient_mass L hχ hψ hn
  have ho := patch_open a K.toSubgroup K.isOpen
  refine Lift.measure_eq_of_mass (compact_containment L.reductive ψ) _ _ h.1 hν₀.1 _ ho
    ⟨1, K.one_mem, rfl⟩ ?_ ?_ (h.2.trans hν₀.2.symm)
  · rw [h.2]
    have ho' : IsOpen (𝒪[k] : Set k) := (ValuativeRel.valuation k).isOpen_integer
    exact pow_ne_zero _ (ho'.measure_pos μ₀.measure ⟨0, (𝒪[k]).zero_mem⟩).ne'
  · rw [h.2]
    have hc : IsCompact (𝒪[k] : Set k) := IsNonarchimedeanLocalField.isCompact_closedBall k 1
    exact ENNReal.pow_ne_top hc.measure_lt_top.ne

end EntryChart

namespace CompactModel.IntegralLift

variable {C : CompactModel i}

/-- Test the counted scalar formula directly on the original Weyl quotient. -/
theorem integrates_iff_realizes (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) (μ₀ : AdditiveHaarMeasure k)
    (π : Representation ℂ (datum χ).M V)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π)))
    [MeasurableSpace a.domain] [BorelSpace a.domain] (ν₀ : Measure a.domain)
    (hν₀ : QuotientMass a C.K μ₀ ν₀) :
    T.Integrates a hχ hψ μ₀ π J ↔ a.Realizes π ν₀ J := by
  let I : Finset (Root 1) := {Sum.inr 0}
  let n : Root 1 → ℕ := fun _ => inversionDimension a
  have hn : ∑ j ∈ I, n j = inversionDimension a := by simp [I, n]
  let c := T.countedEntries a hχ hψ μ₀ n I hn
  let _ := C.level.reductive.smooth
  have : c.chart.measure.IsHaarMeasure := c.chart.haar
  rw [← c.quotient_eq C.level hχ hψ hn ν₀ hν₀,
    Lift.realizes_iff_radicalIntegral (closedComplement a (centralizer_eq C.level a hχ hψ))
      (compact_containment C.level.reductive χ)]
  exact T.integrates_iff_radical a hχ hψ μ₀ π J _ (c.level_mass hn)

end CompactModel.IntegralLift
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
