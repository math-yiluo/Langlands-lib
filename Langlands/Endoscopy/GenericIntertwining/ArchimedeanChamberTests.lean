import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberReal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberComplex
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinedDensity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitApplication

/-! # From split chamber charts to unnormalized line tests -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
  Langlands.LocalFactor.Archimedean ArchimedeanFactors Wall Wall.RealKernel Wall.ComplexKernel
  _root_.MeasureTheory _root_.MeasureTheory.Measure Module WeylLift WeylLift.CompactLabel
open scoped NNReal

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

section WallTests

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

private theorem unscale_laws {μ η : Measure w.domain} {c : ℝ≥0} (hc : 0 < c)
    (h : c • μ = η) (hl : w.MeasureLaw η ∧ IsFiniteMeasureOnCompacts η) :
    w.MeasureLaw μ ∧ IsFiniteMeasureOnCompacts μ := by
  have he : μ = c⁻¹ • η := by rw [← h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [he]
  have := hl.2
  refine ⟨w.measureLaw_of_right ?_, inferInstance⟩
  intro n
  have hn := hl.1.right n
  refine ⟨hn.measurable, ?_⟩
  rw [Measure.map_smul _ hn.measurable.aemeasurable, hn.map_eq]

variable [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

namespace Wall.RootMap

variable {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {ι : SL2.G F →ₜ* G} {J : P.splitPart} (p : RootMap w J ι) (ν : Measure F)

/-- Products on common lines for the field measure before changing the additive character.
The chart axis `J` can differ from the parameter axis `H`. -/
def StandardTests (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (D : WallSpectrum) (H : P.splitPart) : Prop :=
  ∀ (A : w.Continuation σ (ν.map p.forward))
    (C : w.inverseLift.Continuation (w.act σ) (ν.map p.backward))
    {l : ℂ → P.ComplexDual}, CommonLine A C H l → LineTests A C D.standard H l

set_option maxHeartbeats 800000 in
theorem tests_of_measured {c : ℝ≥0} (hr : r ≠ 0) (hc : 0 < c) (he : D.volumeRatio = c)
    (hm : p.Measured (c • ν) (B.rootVolume r b w) (B.rootVolume r a w.inverseLift))
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hH : H ≠ 0)
    (tests : p.StandardTests ν σ D H) :
    HasLineTests w σ (B.rootVolume r b w) (B.rootVolume r a w.inverseLift) D H := by
  obtain ⟨hf,hg⟩ := hm
  rw [Measure.map_smul _ p.continuous_forward.measurable.aemeasurable] at hf
  rw [Measure.map_smul _ p.continuous_backward.measurable.aemeasurable] at hg
  obtain ⟨hμ, fμ⟩ := unscale_laws hc hf (B.rootVolume_laws hr b w)
  obtain ⟨hη, fη⟩ := unscale_laws hc hg (B.rootVolume_laws hr a w.inverseLift)
  let A := w.continuationOfIrreducible hi hu hμ w.hasOppositeRepresentatives
  let C := w.inverseLift.continuationOfIrreducible (w.act_isIrreducible hi)
    (fun g => hu (w.levi g)) hη w.inverseLift.hasOppositeRepresentatives
  obtain ⟨t, ht⟩ := exists_commonLine A C hH
  have e : ENNReal.ofReal D.volumeRatio = c := by rw [he, ENNReal.ofReal_coe_nnreal]
  rw [← hf, ← hg, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, ← e]
  exact ⟨_, _, _, (tests A C ht).changeCharacter⟩

end Wall.RootMap

set_option maxHeartbeats 2000000 in
theorem ChamberRay.tests {ℓ : σ.Space →L[ℂ] ℂ} {α : Dual ℝ P.splitPart}
    (s : ChamberRay w H σ ℓ.toLinearMap D) (v : ChamberVolumes w B r a b D)
    (ha : a.rep = 1) (hb : b.rep = 1) (hr : r ≠ 0) (hP : P.IsMinimal) (hQ : Q.IsMinimal)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hH : H ≠ 0)
    (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    HasLineTests w σ (B.rootVolume r b w) (B.rootVolume r a w.inverseLift) D H := by
  obtain ⟨hw, ray⟩ := s
  obtain ⟨L,T,j,j',hT⟩ := exists_refinements hw hd hn hl
  obtain ⟨hη, fη⟩ := B.rootVolume_laws hr a w.inverseLift
  cases ray with
  | real d hd z c hc hz chart =>
    have p := chart.rootMap hw
    have hm := p.real_measured chart.images ha hb v
    have : IsAddHaarMeasure (realScaledMeasure c hc).measure :=
      IsAddHaarMeasure.nnreal_smul volume hc.ne'
    obtain ⟨hp, hq⟩ := p.rho j j' hT hm.target_eq hη
    simp only [finrank_self, Nat.cast_one] at hp hq
    refine p.tests_of_measured volume hr hc ?_ hm hi hu hH ?_
    · simp [WallSpectrum.volumeRatio, WallBlock.volumeRatio, RealBlocks.singleCharacter,
        realRank, RealBlock.rank, ← hz, Real.sqrt_sq c.coe_nonneg]
    · intro A C l h
      exact (p.source hp).coefficientTests (p.target hq) hP hQ hw hi hu hℓ hd
        (HalfTurnCoefficient.of_chart p chart hd) h
  | complex d hd z c hc hz chart =>
    have p := chart.rootMap hw
    have hm := p.complex_measured chart.images ha hb v
    have hs : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (((2 : ℝ) • H : P.splitPart) : 𝔸) := by
      intro X
      rw [Submodule.coe_smul_of_tower, Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr two_ne_zero)]
      exact hT X
    have : IsAddHaarMeasure LocalFactor.ComplexTate.measure :=
      IsAddHaarMeasure.smul volume (by norm_num) (by norm_num)
    have : IsAddHaarMeasure (complexScaledMeasure c hc).measure :=
      IsAddHaarMeasure.nnreal_smul LocalFactor.ComplexTate.measure hc.ne'
    obtain ⟨hp, hq⟩ := p.rho j j' hs hm.target_eq hη
    simp only [Complex.finrank_real_complex, Nat.cast_ofNat] at hp hq
    refine p.tests_of_measured LocalFactor.ComplexTate.measure hr hc ?_ hm hi hu hH ?_
    · simp [WallSpectrum.volumeRatio, WallBlock.volumeRatio, ComplexBlocks.singleCharacter, hz]
    · intro A C l h
      exact (p.complexSource hp).coefficientTests (p.complexTarget hq) hP hQ hw hi hu hℓ hd
        (CircleCoefficient.of_chart p chart) h

end WallTests

namespace RootSpectrum

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {D : RootSpectrum S} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {cells : CompactLabel S → JacquetCell U} {ℓ : σ.Space →L[ℂ] ℂ}

set_option maxHeartbeats 1200000 in
theorem SplitCharts.wallTests (s : D.SplitCharts σ cells χ ℓ.toLinearMap) (B : RootBases S)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hp : S.IsMinimal) :
    D.WallTests (D.unitBases B r) r σ := by
  intro X Y α ha _ he
  let i := chamber X
  let j := chamber Y
  have hα := ((labeling S).chamber i).subset ha
  have ray := (s.splitRay hα).toChamber X Y ha he
  have hv := (s.unitRays B hr).chamberVolumes X Y ha he
  obtain ⟨δ, hd, hδ⟩ := D.traceAxis (s.walls B hr).traceAxes i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hlost : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  exact ray.tests (ℓ := ℓ) hv rfl rfl hr (minimal hp i) (minimal hp j)
    (i.lift.act_irreducible hi) (i.lift.act_unitary hu) hℓ (D.axisAt_ne i hα)
    hd (inversions_nonempty (i := i) (j := j) ha hlost) hδ

/-- The rescaled bases support the minimal gallery without any separate ambient line tests. -/
theorem SplitCharts.unitPresentation (s : D.SplitCharts σ cells χ ℓ.toLinearMap) (B : RootBases S)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hp : S.IsMinimal)
    (hg : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ)
    (hm : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)) :
    D.SplitPresentation (D.volumeScale (D.unitBases B r) r) (D.unitBases B r) r σ cells χ ℓ :=
  s.presentation hr hi hu hℓ hp (D.cartanPaired_unitBases B r) (s.wallTests B hr hi hu hℓ hp) hg hm

end RootSpectrum

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
