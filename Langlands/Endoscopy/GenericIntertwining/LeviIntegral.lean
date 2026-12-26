import Langlands.Endoscopy.GenericIntertwining.LeviMass
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationProof

/-! # Constructing a same-Levi integral on the Weyl convergence domain -/

open Filter Topology MeasureTheory
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open QuotientIntegration WeylProductCoordinates

universe u v

namespace Lift

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic G} (w : Lift D E) {π : Representation ℂ D.M V}
    (J : (D.ind π).IntertwiningMap (E.ind (w.act π)))

/-- Pull the output back to the parabolic with the original Levi. -/
def toLeviIntegral : (D.ind π).IntertwiningMap (w.pullback.toParabolic.ind π) :=
  (w.transports_pullback.conjugator.left π).symm.toIntertwiningMap.comp J

theorem toLeviIntegral_eval (f : D.sections π) (g : G) :
    w.pullback.toParabolic.eval π (w.toLeviIntegral J f) g =
      E.eval (w.act π) (J f) (w.rep * g) :=
  w.transports_pullback.conjugator_left_symm_eval π (J f) g

variable [MeasurableSpace w.domain] [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
    {μ : Measure w.domain} {ν : Measure (WeylQuotient D.N w.pullback.N 1)}

open HarmonicAnalysis.SmoothWeakIntegral

/-- Absolute convergence and the value both pull back, without having to
supply an independent same-Levi operator. -/
theorem realizes_toLeviIntegral (hm : MeasurePreserving w.transports_pullback.quotient ν μ)
    (h : w.Realizes π μ J) : D.toLevi.Realizes w.pullback π ν (w.toLeviIntegral J) := by
  intro f g
  obtain ⟨H, hH, ht⟩ := h f (w.rep * g)
  refine ⟨fun q => H (w.transports_pullback.quotient q), ?_, ?_⟩
  · intro v
    dsimp only
    rw [Transports.quotient_mk, hH]
    change D.eval π f _ = D.eval π f _
    congr 1
    group
  · rw [toLeviIntegral_eval]
    intro ℓ
    refine ⟨hm.integrable_comp_of_integrable (ht ℓ).1, ?_⟩
    have ha := (ht ℓ).1.aestronglyMeasurable
    rw [← hm.map_eq] at ha
    rw [← integral_map hm.measurable.aemeasurable ha, hm.map_eq]
    exact (ht ℓ).2

/-- Characterization on the convergence domain, including uniqueness among
all operators realizing the same-Levi integral there. -/
theorem realizes_iff_toLeviIntegral (hm : MeasurePreserving w.transports_pullback.quotient ν μ)
    (h : w.Realizes π μ J) (hd : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    (B : (D.ind π).IntertwiningMap (w.pullback.toParabolic.ind π)) :
    D.toLevi.Realizes w.pullback π ν B ↔ B = w.toLeviIntegral J := by
  refine ⟨fun hb => ?_, fun he => he.symm ▸ w.realizes_toLeviIntegral J hm h⟩
  have he := weylDecomposition w w.pullback w.transports_pullback π hd hπ μ ν hm J B h hb
  rw [he]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change B f = (w.transports_pullback.conjugator.left π).symm
    ((1 : ℂ) • (w.transports_pullback.conjugator.left π) (B f))
  rw [one_smul, Representation.Equiv.symm_apply_apply]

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

namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {π : ℂ → Representation ℂ (datum χ).M V}
    (X : IntegralFamily T μ₀ w π)

/-- One invariant measure with the prescribed mass realizes the pulled
operator at every point of the initial domain. -/
theorem exists_levi_integral (hw : w.rep ∈ C.K) :
    ∃ ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1),
      (∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν) ∧
      ν (w.leviPatch C.K.toSubgroup) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w ∧
      ∀ z (hz : z ∈ X.start) (B : ((datum χ).ind (π z)).IntertwiningMap
        (w.pullback.toParabolic.ind (π z))),
        ((datum χ).toLevi.Realizes w.pullback (π z) ν B ↔
          B = w.toLeviIntegral (X.J z (X.regular z hz))) := by
  obtain ⟨ν, hν, hm⟩ := X.exists_levi_measure hw
  refine ⟨ν, hν, hm, ?_⟩
  intro z hz B
  have h := (T.integrates_iff_realizes w X.source X.target μ₀ (π z) _ _
    (QuotientMass.of_levi hw hν hm)).mp (X.integral z hz)
  exact w.realizes_iff_toLeviIntegral _ ⟨w.transports_pullback.quotient.measurable, rfl⟩ h
    (levi_isClosed χ) (X.smooth z) B

/-- For a family containing the pulled entry on the initial domain, both
the measure and the overlap required by the comparison are automatic. -/
theorem presentation_of_entry (hw : w.rep ∈ C.K) {S₀ : Set (LeviParabolic (datum χ).M)}
    (hs : (datum χ).toLevi ∈ S₀) (ht : w.pullback ∈ S₀)
    {L : ∀ z, SameLeviFamily (datum χ).M (π z)}
    (hL : SameLeviFamily.MeromorphicOn C.K.toSubgroup S₀ π L)
    (he : ∀ z (hz : z ∈ X.start), L z (datum χ).toLevi w.pullback =
      w.toLeviIntegral (X.J z (X.regular z hz)))
    (ho : IsOpen X.start) (hne : X.start.Nonempty) :
    ∃ ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1), X.LeviPresentation S₀ L ν := by
  obtain ⟨ν, hν, hm, h⟩ := X.exists_levi_integral hw
  obtain ⟨s, h₀⟩ := hne
  refine ⟨ν, hw, hs, ht, hL, QuotientMass.of_levi hw hν hm,
    w.transports_pullback.quotient.measurable, s, ?_⟩
  apply Eventually.frequently
  apply (eventually_mem_set.mpr (ho.mem_nhds h₀)).filter_mono nhdsWithin_le_nhds |>.mono
  exact fun z hz => ⟨hz, (h z hz _).mpr (he z hz)⟩

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
