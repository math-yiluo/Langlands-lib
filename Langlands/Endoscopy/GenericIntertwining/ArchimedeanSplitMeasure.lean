import Langlands.Endoscopy.GenericIntertwining.ArchimedeanVolumeGallery
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitApplication

/-! # Independence and computation of the split quotient measure -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.HarmonicAnalysis ArchimedeanFactors _root_.MeasureTheory
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean
  WeylLift WeylLift.CompactLabel Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

private theorem change_smul {w w' : WeylLift P T} (e : w = w') (μ : Measure w.domain)
    (d : ℝ≥0) : changeMeasure e (d • μ) = d • changeMeasure e μ := by
  subst w'
  rfl

theorem RootBases.RelativeVolume.label {B C : RootBases S} {r s d : ℝ≥0} {j : CompactLabel S}
    (h : B.RelativeVolume C r s (baseLabel S) j d) :
    C.labelMeasure s j = d • B.labelMeasure r j := by
  unfold RelativeVolume at h
  rw [labelMeasure, h]
  exact change_smul (base_ratio j) _ d

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

/-- Changing the ambient measure preserves the actual pushed-forward split measure. -/
theorem SplitWall.remeasure {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a j : JacquetCell U} {η μ : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts μ]
    (s : SplitWall R χ w σ ω a j η L H q) (hη : w.MeasureLaw η) (hn : η ≠ 0)
    (hμ : w.MeasureLaw μ) (hm : μ ≠ 0) :
    ∃ d, SplitWall R χ w σ ω a j μ L H d ∧ d • μ = q • η := by
  cases s with
  | @real P Q w σ ℓ ι _ _ p hw hu hi hℓ d hd b a c hc ha tests cells η =>
    refine ⟨_, .real p hw hu hi hℓ d hd b a c hc ha tests cells μ, ?_⟩
    let ν := realScaledMeasure c hc
    have := p.finite_quotientMeasure ν hw
    have := w.finite_ambientMeasure (p.quotientMeasure ν w)
    have hs := w.ambient.quotientScale_spec (w.ambientMeasure (p.quotientMeasure ν w))
    have hl := w.measureLaw_ambientMeasure _ (p.law ν hw)
    have hz := p.ambient_nonzero ν w
    exact (hs μ hl hz hμ hm).2.symm.trans (hs η hl hz hη hn).2
  | @complex P Q w σ ℓ ι _ _ p hw hu hi hℓ d hd b a c hc ha tests cells η =>
    refine ⟨_, .complex p hw hu hi hℓ d hd b a c hc ha tests cells μ, ?_⟩
    let ν := complexScaledMeasure c hc
    have := p.finite_quotientMeasure ν hw
    have := w.finite_ambientMeasure (p.quotientMeasure ν w)
    have hs := w.ambient.quotientScale_spec (w.ambientMeasure (p.quotientMeasure ν w))
    have hl := w.measureLaw_ambientMeasure _ (p.law ν hw)
    have hz := p.ambient_nonzero ν w
    exact (hs μ hl hz hμ hm).2.symm.trans (hs η hl hz hη hn).2

namespace RootSpectrum

/-- A quotient without a basis parameter. Under `SplitCharts` the initial bases
and the nonzero scale used in the construction are immaterial. -/
def splitMeasure (D : RootSpectrum S) (j : CompactLabel S) : Measure j.lift.domain :=
  D.unitMeasure Classical.ofNonempty 1 j

variable {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
  {cells : CompactLabel S → JacquetCell U} {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0}
  {B : RootBases S} {r s : ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem SplitWalls.unitMeasure_eq (h : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0)
    (C : RootBases S) (hs : s ≠ 0) (j : CompactLabel S) :
    D.unitMeasure C s j = (∏ α ∈ (labeling S).crossings (baseLabel S) j, q α) • B.labelMeasure r j := by
  let A := D.unitBases C s
  apply RootBases.RelativeVolume.label (C := A)
  apply RootBases.RelativeVolume.gallery hr hs (↑((labeling S).crossings (baseLabel S) j)) q
    _ (fun _ he => he)
  intro X Y α ha hw he hα
  obtain ⟨l,n,hl,hn,hwall⟩ := h X Y α ha hw he
  refine ⟨l,n,hl,hn,?_⟩
  have := B.finite r l.lift n.lift hr
  have := A.finite s l.lift n.lift hs
  obtain ⟨d,hd,eq⟩ := hwall.remeasure (B.measureLaw r l.lift n.lift hr)
    (B.nonzero r l.lift n.lift hr) (A.measureLaw s l.lift n.lift hs) (A.nonzero s l.lift n.lift hs)
  rw [hl] at ha
  rw [hl,hn] at he
  have hD : D.RealizedAt (fun _ => d) A s σ cells χ ω α := ⟨l,n,ha,he,hd⟩
  have hd1 : d = 1 := (hD.volumeScale_eq hs).symm.trans (h.charts.scale_one C hs j α hα)
  rw [hd1, one_smul] at eq
  exact eq

theorem SplitWalls.splitMeasure_eq (h : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0)
    (j : CompactLabel S) :
    D.splitMeasure j = (∏ α ∈ (labeling S).crossings (baseLabel S) j, q α) • B.labelMeasure r j :=
  h.unitMeasure_eq hr _ one_ne_zero j

theorem SplitCharts.unitMeasure_eq (h : D.SplitCharts σ cells χ ω) (B : RootBases S) (hr : r ≠ 0)
    (j : CompactLabel S) : D.unitMeasure B r j = D.splitMeasure j :=
  ((h.walls B hr).unitMeasure_eq hr B hr j).trans ((h.walls B hr).splitMeasure_eq hr j).symm

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
