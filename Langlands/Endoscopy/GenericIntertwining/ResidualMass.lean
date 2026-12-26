import Langlands.Endoscopy.GenericIntertwining.QuotientHaar
import Langlands.Endoscopy.GenericIntertwining.Translation
import Langlands.Endoscopy.GenericIntertwining.RationalLifts
import Langlands.Endoscopy.GenericIntertwining.WeylPrefix

/-! # The residual Weyl integral with the original scalar measure -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory QuotientIntegration WeylProductCoordinates _root_.Topology Filter

universe u v

namespace Conjugator

variable {G : Type u} [Group G] [TopologicalSpace G] {D E F : Parabolic G}
  (ε : Conjugator D F) (w : Lift D E)

/-- Translation identifies the two images of a level without changing representatives. -/
theorem quotient_patch (K : Subgroup G) :
    ε.quotient w ⁻¹' patch w K = patch (ε.residual w) K := by
  ext y
  constructor
  · rintro ⟨n, hn, he⟩
    exact ⟨n, hn, (ε.quotient w).injective ((ε.quotient_mk w n).trans he)⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, (ε.quotient_mk w n).symm⟩

variable [NonarchimedeanGroup G]
  [MeasurableSpace (ε.residual w).domain] [BorelSpace (ε.residual w).domain]
  [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- The measure on the original quotient induced by the residual quotient,
using the same representatives in the target radical. -/
def translateMeasure (ν : Measure (ε.residual w).domain) : Measure w.domain :=
  ν.map (ε.quotient w)

/-- Pushforward along the identity on representatives preserves right invariance. -/
theorem quotient_invariant (ν : Measure (ε.residual w).domain)
    (hν : ∀ g : E.N, MeasurePreserving (rightTranslate (ε.residual w).kernel g) ν ν)
    (g : E.N) : MeasurePreserving (rightTranslate w.kernel g)
      (ε.translateMeasure w ν) (ε.translateMeasure w ν) := by
  unfold translateMeasure
  have he : (rightTranslate w.kernel g) ∘ (ε.quotient w) =
      (ε.quotient w) ∘ (rightTranslate (ε.residual w).kernel g) := by
    funext y
    induction y using Quotient.inductionOn with
    | h n =>
      rw [Function.comp_apply, ε.quotient_mk, Function.comp_apply]
      exact (ε.quotient_mk w (n * g)).symm
  have ht := (rightTranslate w.kernel g).continuous.measurable
  have hq := (ε.quotient w).measurable
  refine ⟨ht, ?_⟩
  rw [Measure.map_map ht hq, he, ← Measure.map_map hq (hν g).measurable, (hν g).map_eq]

end Conjugator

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
attribute [local instance] quotientFieldCountable

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]


variable (ε : Conjugator (datum χ) (datum ψ)) (w : Lift (datum χ) (datum ξ))

omit [LocallyOfFiniteType G.X.hom] [MeasurableSpace k] [BorelSpace k] in
/-- Matching cocharacters give the same tangent dimension in the two inversions. -/
theorem residual_dimension (hε : moved χ ε.rep = ψ) :
    inversionDimension (ε.residual w) = inversionDimension w := by
  have he : moved ψ (ε.residual w).rep = moved χ w.rep := by
    change moved ψ (w.rep * ε.rep⁻¹) = _
    refine (congrArg (fun c => moved c (w.rep * ε.rep⁻¹)) hε.symm).trans ?_
    rw [← moved_mul, inv_mul_cancel_right]
  unfold inversionDimension
  rw [he]

omit [BorelSpace k] in
/-- The scalar normalization of the original quotient is the pushforward of
that for the residual lift. -/
theorem QuotientMass.translate (hε : moved χ ε.rep = ψ)
    [MeasurableSpace (ε.residual w).domain] [BorelSpace (ε.residual w).domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {μ₀ : AdditiveHaarMeasure k} {ν : Measure (ε.residual w).domain}
    (hν : QuotientMass (ε.residual w) K μ₀ ν) :
    QuotientMass w K μ₀ (ε.translateMeasure w ν) := by
  unfold Conjugator.translateMeasure
  refine ⟨ε.quotient_invariant w ν hν.1, ?_⟩
  rw [Measure.map_apply (ε.quotient w).measurable (patch_open w _ K.isOpen).measurableSet,
    ε.quotient_patch, hν.2, residual_dimension ε w hε]

namespace CompactModel.IntegralLift

variable {C : CompactModel i}

/-- Translation preserves the counted integral on the nose. -/
theorem integrates_translate (T : C.IntegralLift) (hε : moved χ ε.rep = ψ)
    (hs : OnTorus i (moved χ w.rep)) (ht : OnTorus i ξ)
    (hu : OnTorus i (moved ψ (ε.residual w).rep)) (μ₀ : AdditiveHaarMeasure k)
    (π : Representation ℂ (datum χ).M V)
    (J : ((datum ψ).ind (ε.toLift.act π)).IntertwiningMap
      ((datum ξ).ind ((ε.residual w).act (ε.toLift.act π))))
    (hJ : T.Integrates (ε.residual w) hu ht μ₀ (ε.toLift.act π) J) :
    T.Integrates w hs ht μ₀ π (ε.translate w π J) := by
  let : MeasurableSpace (ε.residual w).domain := borel _
  let : BorelSpace (ε.residual w).domain := ⟨rfl⟩
  let : MeasurableSpace w.domain := borel _
  let : BorelSpace w.domain := ⟨rfl⟩
  let I : Finset (Root 1) := {Sum.inr 0}
  let n : Root 1 → ℕ := fun _ => inversionDimension (ε.residual w)
  have hn : ∑ j ∈ I, n j = inversionDimension (ε.residual w) := by simp [I, n]
  let c := T.countedEntries (ε.residual w) hu ht μ₀ n I hn
  have hm := c.quotient_mass C.level hu ht hn
  apply (T.integrates_iff_realizes w hs ht μ₀ π _ _ (hm.translate ε w hε)).mpr
  exact ε.realizes_translate w π
    ((T.integrates_iff_realizes (ε.residual w) hu ht μ₀ _ J _ hm).mp hJ)

end CompactModel.IntegralLift

namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {π : ℂ → Representation ℂ (datum χ).M V}
    (X : IntegralFamily T μ₀ w π)
    (Y : IntegralFamily T μ₀ (ε.residual w) (fun z => ε.toLift.act (π z)))

omit [BorelSpace k] in
/-- A flat input on the original source translates to a flat input on the
residual source. Target alignment leaves the compact evaluations unchanged. -/
theorem translated_quotients (hK : ε.rep ∈ C.K) :
    CompactQuotients C.K.toSubgroup (S := Y.domain)
      (fun z hz => ε.translate w (π z) (Y.J z hz)) := by
  intro f hf
  have ht := Y.quotients (fun z => ε.left (π z) (f z)) (ε.flat hK hf)
  have he : (fun z (hz : Y.domain z) => (datum ξ).restrictTo C.K.toSubgroup (w.act (π z))
      (ε.translate w (π z) (Y.J z hz) (f z))) =
      (fun z (hz : Y.domain z) => (datum ξ).restrictTo C.K.toSubgroup
        ((ε.residual w).act (ε.toLift.act (π z))) (Y.J z hz (ε.left (π z) (f z)))) := by
    funext z hz g
    exact ε.translate_eval w (π z) (Y.J z hz) (f z) g.val
  rw [he]
  exact ht

/-- The original and residual presentations may have different regular sets.
An accumulating overlap of the two integral regions suffices. -/
theorem eq_translate_of_overlap (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K)
    {s : ℂ} (ho : ∃ᶠ z in 𝓝[≠] s, z ∈ X.start ∧ z ∈ Y.start)
    (z : ℂ) (hz : X.domain z) (hy : Y.domain z) :
    X.J z hz = ε.translate w (π z) (Y.J z hy) := by
  refine X.quotients.eq_of_overlap (translated_quotients ε w Y hK)
    (C.iwasawa ξ) X.lifts (s := s) ?_ z hz hy
  refine ho.mono fun t ht => ⟨X.regular t ht.1, Y.regular t ht.2, ?_⟩
  exact (X.integral t ht.1).unique (X.smooth t)
    (T.integrates_translate ε w hε X.source X.target Y.source μ₀ (π t) _ (Y.integral t ht.2))

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
