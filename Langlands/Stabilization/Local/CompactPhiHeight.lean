import Langlands.Stabilization.Local.CompactPhi
import Langlands.Stabilization.Local.HeightCutoff

/-! # Height multipliers for the compact map and its extension -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.CompactSpectrum
open BaseChange HarmonicAnalysis Chamber Spectral

universe u v w t r s a z

variable {M : Type u} [Group M] [TopologicalSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w}
    {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G]
    {I : Type s} (S : CompactSpectrum.{u,v,w,t,r,s} O G I)
    {E : Type a} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

/-- The original weighted character on a single height fiber transforms
under ambient imaginary twists, wherever both evaluations are regular. -/
def WeightedTwists (C : HeightChart G Λ)
    (lift : ∀ i, RealTorus Λ → (S.family i).Parameter) : Prop :=
  ∀ (f : SchwartzBruhat G) (y : Λ) i (ν : RealTorus Λ) z,
    denominator (S.family i).poles z ≠ 0 →
    denominator (S.family i).poles (translate (lift i ν) z) ≠ 0 →
    (S.family i).J (C.compactCut (HeightChart.point y) f) (translate (lift i ν) z, 1) =
      phase y ν * (S.family i).J (C.compactCut (HeightChart.point y) f) (z, 1)

variable [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

/-- Each induced trace comes from an admissible representation with a
twisting operator, compatibly with the ambient twists. -/
def InducedTwists (A : HeightChart M Λ) (dm : Measure M) [dm.IsHaarMeasure]
    (lift : ∀ i, RealTorus Λ → (S.family i).Parameter) : Prop :=
  ∀ i (μ : (S.family i).Parameter), ∃ (V : Type z) (_ : AddCommGroup V) (_ : Module ℂ V)
    (ρ : Representation ℂ M V) (hρ : IsAdmissible ρ) (W : Module.End ℂ V),
    ∀ φ : SchwartzBruhat M,
      S.trace i μ (O.compact.classOf φ) = twistedDistribution dm ρ hρ W φ ∧
      ∀ ν, S.trace i (lift i ν + μ) (O.compact.classOf φ) =
        imaginaryTrace A.linear A.loc A.origin dm ρ hρ W ν φ

/-- The ambient multiplier identity VIII.1.4(5) and the unique extension
VIII.1.4(6) for the map characterized by its compact weighted characters. -/
def CompactPhiHeightStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
    {D : HeightChart M B} {ι : Type w} {O : OrbitalChart D ι}
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {I : Type s} (S : CompactSpectrum.{u,v,w,t,r,s} O G I),
    S.Matches → S.FiniteAtLevel → S.PaleyWiener →
    ∀ {E : Type a} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    FullLattice Λ →
    ∀ (C : HeightChart G Λ) (A : HeightChart M Λ) (p : B → Λ),
    (∀ m, A.height m = p (D.height m)) →
    ∀ (dm : Measure M) [dm.IsHaarMeasure] (lift : ∀ i, RealTorus Λ → (S.family i).Parameter),
    S.WeightedTwists C lift → InducedTwists.{u,v,w,t,r,s,a,z} S A dm lift →
    ∀ T, S.Represents T → O.RespectsHeight C p T ∧
      ∃! U, O.IsExtension C p T U

end Langlands.Stabilization.Local.CompactSpectrum
