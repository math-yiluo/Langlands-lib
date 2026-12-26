import Langlands.Endoscopy.GenericIntertwining.LeviScaling

/-! # Level mass on the same-Levi quotient -/

open Filter Topology MeasureTheory
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open QuotientIntegration WeylProductCoordinates

universe u v

namespace Lift

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {D E : Parabolic G} (w : Lift D E)

abbrev leviKernel := (movedRadical D.N 1).subgroupOf w.pullback.N

/-- Image of the compact level on the domain of the same-Levi integral. -/
def leviPatch (K : Subgroup G) : Set (WeylQuotient D.N w.pullback.N 1) :=
  leftQuotientMap w.leviKernel '' {n : w.pullback.N | (n : G) ∈ K}

/-- The representative in the pulled-back radical corresponding to a given
representative in the target radical. -/
def preimageRadical (n : E.N) : w.pullback.N :=
  ⟨w.rep⁻¹ * n.val * w.rep, (w.transports_pullback.radical _).mpr (by
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]; exact n.property)⟩

@[simp] theorem quotient_preimageRadical (n : E.N) :
    w.transports_pullback.quotient (Quotient.mk _ (w.preimageRadical n)) = Quotient.mk _ n := by
  rw [Transports.quotient_mk]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change w.rep * (w.rep⁻¹ * n.val * w.rep) * w.rep⁻¹ = n.val
  rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]

/-- A compact Weyl representative identifies the two patches of the same level. -/
theorem quotient_leviPatch {K : Subgroup G} (hw : w.rep ∈ K) :
    w.transports_pullback.quotient ⁻¹' patch w K = w.leviPatch K := by
  ext y
  constructor
  · rintro ⟨n, hn, he⟩
    exact ⟨w.preimageRadical n, K.mul_mem (K.mul_mem (K.inv_mem hw) hn) hw,
      w.transports_pullback.quotient.injective ((w.quotient_preimageRadical n).trans he)⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨_, (w.transports_pullback.radical n).mp n.property⟩,
      K.mul_mem (K.mul_mem hw hn) (K.inv_mem hw), rfl⟩

/-- The quotient identification intertwines right translations by conjugate elements. -/
theorem quotient_right (n : E.N) :
    (rightTranslate w.kernel n) ∘ w.transports_pullback.quotient =
      w.transports_pullback.quotient ∘ (rightTranslate w.leviKernel (w.preimageRadical n)) := by
  funext y
  induction y using Quotient.inductionOn with
  | h a =>
    rw [Function.comp_apply, Transports.quotient_mk, Function.comp_apply]
    change Quotient.mk _ ((⟨_, (w.transports_pullback.radical a).mp a.property⟩ : E.N) * n) =
      w.transports_pullback.quotient (Quotient.mk _ (a * w.preimageRadical n))
    rw [Transports.quotient_mk]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change w.rep * a.val * w.rep⁻¹ * n.val =
      w.rep * (a.val * (w.rep⁻¹ * n.val * w.rep)) * w.rep⁻¹
    group

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N w.pullback.N 1)]

theorem quotient_levi_invariant (ν : Measure (WeylQuotient D.N w.pullback.N 1))
    (hν : ∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν)
    (n : E.N) : MeasurePreserving (rightTranslate w.kernel n)
      (ν.map w.transports_pullback.quotient) (ν.map w.transports_pullback.quotient) := by
  have hn := (rightTranslate w.kernel n).continuous.measurable
  have hq := w.transports_pullback.quotient.measurable
  refine ⟨hn, ?_⟩
  rw [Measure.map_map hn hq, w.quotient_right,
    ← Measure.map_map hq (hν _).measurable, (hν _).map_eq]

/-- Pulling an invariant measure back to the same-Levi quotient gives an
invariant measure there. -/
theorem quotient_pull_invariant (μ : Measure w.domain)
    (hμ : ∀ n : E.N, MeasurePreserving (rightTranslate w.kernel n) μ μ)
    (a : w.pullback.N) : MeasurePreserving (rightTranslate w.leviKernel a)
      (μ.map w.transports_pullback.quotient.symm) (μ.map w.transports_pullback.quotient.symm) := by
  let e := w.transports_pullback.quotient
  let n : E.N := ⟨_, (w.transports_pullback.radical a).mp a.property⟩
  have h : w.preimageRadical n = a := by
    apply Subtype.ext
    change w.rep⁻¹ * (w.rep * a.val * w.rep⁻¹) * w.rep = a.val
    group
  have he : (rightTranslate w.leviKernel a) ∘ e.symm = e.symm ∘ (rightTranslate w.kernel n) := by
    funext y
    apply e.injective
    have hx := congrFun (w.quotient_right n) (e.symm y)
    change rightTranslate w.kernel n (e (e.symm y)) =
      e (rightTranslate w.leviKernel (w.preimageRadical n) (e.symm y)) at hx
    rw [h, e.apply_symm_apply] at hx
    rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
    exact hx.symm
  have ha := (rightTranslate w.leviKernel a).continuous.measurable
  refine ⟨ha, ?_⟩
  change (μ.map e.symm).map _ = μ.map e.symm
  rw [Measure.map_map ha e.symm.measurable, he,
    ← Measure.map_map e.symm.measurable (hμ n).measurable, (hμ n).map_eq]

end Lift

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open MeasureTheory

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

open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
attribute [local instance] quotientFieldCountable

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]

variable {w : Lift (datum χ) (datum ψ)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    {μ₀ : AdditiveHaarMeasure k}

omit [BorelSpace k] in
/-- The count for the same-Levi level is exactly the tangent dimension
already used in the Weyl integral. -/
theorem QuotientMass.of_levi {K : OpenSubgroup (RationalPoint k G.X)} (hw : w.rep ∈ K)
    (hν : ∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν)
    (hm : ν (w.leviPatch K.toSubgroup) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w) :
    QuotientMass w K μ₀ (ν.map w.transports_pullback.quotient) := by
  refine ⟨w.quotient_levi_invariant ν hν, ?_⟩
  rw [Measure.map_apply w.transports_pullback.quotient.measurable
    (patch_open w _ K.isOpen).measurableSet, w.quotient_leviPatch hw, hm]

namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {π : ℂ → Representation ℂ (datum χ).M V}
    {S₀ : Set (LeviParabolic (datum χ).M)} {L : ∀ z, SameLeviFamily (datum χ).M (π z)}
    (X : IntegralFamily T μ₀ w π)

open ClassicalTable SignedPermutation

include X in
/-- The counted chart of the Weyl integral supplies a same-Levi measure
with the required right invariance and compact mass. -/
theorem exists_levi_measure (hw : w.rep ∈ C.K) :
    ∃ ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1),
      (∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν) ∧
        ν (w.leviPatch C.K.toSubgroup) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w := by
  let I : Finset (Root 1) := {Sum.inr 0}
  let n : Root 1 → ℕ := fun _ => inversionDimension w
  have hn : ∑ j ∈ I, n j = inversionDimension w := by simp [I, n]
  let c := T.countedEntries w X.source X.target μ₀ n I hn
  have hm := c.quotient_mass C.level X.source X.target hn
  let e := w.transports_pullback.quotient
  refine ⟨_, w.quotient_pull_invariant _ hm.1, ?_⟩
  rw [← w.quotient_leviPatch hw, ← Measure.map_apply e.measurable
    (patch_open w _ C.K.isOpen).measurableSet, Measure.map_map e.measurable e.symm.measurable]
  have he : e ∘ e.symm = id := funext e.apply_symm_apply
  rw [he, Measure.map_id]
  exact hm.2

omit [BorelSpace k] in
/-- Form a presentation from the same-Levi measure, meromorphic family and
one common interior point of the two regions of absolute convergence. -/
theorem LeviPresentation.of_level (hw : w.rep ∈ C.K) (hs : (datum χ).toLevi ∈ S₀)
    (ht : w.pullback ∈ S₀) (hL : SameLeviFamily.MeromorphicOn C.K.toSubgroup S₀ π L)
    (hν : ∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν)
    (hm : ν (w.leviPatch C.K.toSubgroup) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w)
    {s : ℂ} (hx : X.start ∈ 𝓝 s)
    (hi : ∀ᶠ z in 𝓝 s, (datum χ).toLevi.Realizes w.pullback (π z) ν
      (L z (datum χ).toLevi w.pullback)) : X.LeviPresentation S₀ L ν := by
  refine ⟨hw, hs, ht, hL, QuotientMass.of_levi hw hν hm,
    w.transports_pullback.quotient.measurable, s, ?_⟩
  exact (((eventually_mem_set.mpr hx).and hi).filter_mono nhdsWithin_le_nhds).frequently

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
