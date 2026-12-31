import Langlands.Endoscopy.CoTempered.FlagRawPull
import Langlands.Endoscopy.CoTempered.FlagSixMeasures

/-! # Unnormalized families on the source pairs of a flag path -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData
open GenericIntertwining Mixed FlagLiftProducts
attribute [local instance] domainMeasurable domainBorel

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K} {I : A.IntegralData B}
  {m : ℝ≥0} {s : Parameters b k → ℂ} (H : I.Calibrated m s) {D : Parabolic G}
local notation "w₀" => I.change.w
local notation "Λ" => Parameters b k

/-- Before any translation, the measure of the unscaled integral is the
measure on the initial pair fixed by the compact orbit. -/
theorem Calibrated.raw_first (c : ScalarRatio s) :
    MeromorphicPair K.toSubgroup A.D.toLevi (w₀).pullback A.mixedRep (I.raw s) ∧
    ∀ p, A.χ p ∈ I.Ω → A.D.toLevi.Realizes (w₀).pullback (A.mixedRep p)
      (pairVolume A.compact _ _ H.covers m) (I.raw s p) := by
  refine ⟨I.raw_meromorphic s H.scalar c,?_⟩
  intro p hp
  have eq := ((I.J ⟨A.χ p,hp⟩).leviMeasure_eq_iff _).mpr
    ((H.measure _).trans (firstVolume A.compact (w₀) H.covers m).symm)
  rw [← eq]
  exact I.raw_realizes s p hp

/-- Unscaled integral on the two successive pullbacks by the partial lifts. -/
def rawAlong (I : A.IntegralData B) (s : Λ → ℂ) (a : Lift D A.D)
    {π : Λ → Representation ℂ D.M A.A} (ha : ∀ p, A.mixedRep p = a.act (π p)) (p : Λ) :
    (a.pullback.toParabolic.ind (π p)).IntertwiningMap
      ((FlagLiftProducts.join a I.change.w).pullback.toParabolic.ind (π p)) :=
  pullEntry a.transports_pullback (stepTarget a I.change.w) (ha p) (I.raw s p)

theorem Calibrated.raw_later (a : Lift D A.D) (hk : a.rep ∈ K)
    {π : Λ → Representation ℂ D.M A.A} (ha : ∀ p, A.mixedRep p = a.act (π p))
    (c : ScalarRatio s) :
    MeromorphicPair K.toSubgroup a.pullback (FlagLiftProducts.join a (w₀)).pullback π
      (I.rawAlong s a (π := π) ha) ∧
    ∀ p, A.χ p ∈ I.Ω → a.pullback.Realizes (FlagLiftProducts.join a (w₀)).pullback (π p)
      (pairVolume A.compact _ _ (coveredAlong a (w₀) H.covers) m)
      (I.rawAlong s a (π := π) ha p) := by
  refine ⟨pullEntry_meromorphic a.transports_pullback (stepTarget a (w₀))
    (K := K.toSubgroup) hk (π := π) (σ := A.mixedRep) ha (I.raw_meromorphic s H.scalar c),?_⟩
  intro p hp
  let μ := pairVolume A.compact _ _ (coveredAlong a (w₀) H.covers) m
  have eq : (I.J ⟨A.χ p,hp⟩).leviMeasure = μ.map (stepChart a (w₀)) := by
    apply ((I.J ⟨_,hp⟩).leviMeasure_eq_iff _).mpr
    rw [Measure.map_map (w₀).transports_pullback.quotient.measurable
      (stepChart a (w₀)).measurable]
    exact (H.measure _).trans (laterVolume A.compact a (w₀) hk H.covers m).symm
  exact pullEntry_realizes a.transports_pullback (stepTarget a (w₀))
    (π := π p) (ha p) (stepChart a (w₀)) (fun _ => rfl)
    (μ := μ) (T := I.raw s p) (eq ▸ I.raw_realizes s p hp)

end Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagSeries
universe u v

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean affine finiteType monoSplit monoFactor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k : ℕ} {X : FlagSeries.{u,v} G b k} {C : FlagCompact G}

/-- A single nonzero value suffices for the scalar hypothesis of the raw
construction for an ordered flag integral. -/
def Scale.scalarRatio (d : Scale X C) (h : ∃ p, d.ratio p ≠ 0) : ScalarRatio d.ratio := by
  let := (Plancherel.isClosed_parabolicLeviPointSubgroup X.r).locallyCompactSpace
  have ht : (X.series C).EntireTwists := (Valuations.rational X.r X.δ).entire
  refine ⟨fun p => d.num.val ((X.series C).χ p),fun p => d.den.val ((X.series C).χ p),
    ht.regular _, ht.regular _,?_,d.regular,fun _ _ _ => rfl⟩
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun hz => hp (by simp only [Scale.ratio,hz,zero_div])⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagSeries
