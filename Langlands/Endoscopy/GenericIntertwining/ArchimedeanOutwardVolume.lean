import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPositionComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryComparison

/-! # Entry measures for the normalization detected on outward walls -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module WeylLift WeylLift.CompactLabel
  Component PhaseCoordinate
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {D : RootSpectrum S} {a : ℝˣ}
  {J K : Type*} {e : J → Dual ℝ 𝔸} {f : K → Dual ℝ 𝔸}
  {j : CompactLabel S} {s : ℝ≥0}

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}

namespace RootSpectrum

/-- Multiplier for target entry volume, expressed in the source frame at scale `s`. -/
def entryMultiplier (D : RootSpectrum S) (B : EntryFrame S e) (s : ℝ≥0) (a : ℝˣ)
    (j : CompactLabel S) (z : S.ComplexDual) : ℂ :=
  ((D.entryCorrection B s j : ℝ) : ℂ) * D.groundProduct a (groundScale a) (groundScale_pos a) j z

set_option maxHeartbeats 1000000 in
theorem OutwardWalls.measure_eq {B C : RootBases S} {r : ℝ≥0} {q : Dual ℝ S.splitPart → ℝ≥0}
    (h : D.OutwardWalls q B r σ cells χ ω) (hr : r ≠ 0) (hs : s ≠ 0)
    (hc : D.UnitRays C s) (j : CompactLabel S) :
    C.labelMeasure s j = (∏ α ∈ (labeling S).crossings (baseLabel S) j, q α) • B.labelMeasure r j := by
  apply RootBases.RelativeVolume.label
  apply RootBases.RelativeVolume.gallery hr hs ((labeling S).pos (baseLabel S)) q _
    (fun _ he => (((labeling S).mem_crossings _ _).mp he).1)
  intro X Y α ha hw he hb
  obtain ⟨l,n,hl,hn,hwall⟩ := h X Y α hb ha hw he
  refine ⟨l,n,hl,hn,?_⟩
  have := B.finite r l.lift n.lift hr
  have := C.finite s l.lift n.lift hs
  obtain ⟨d,hd,eq⟩ := hwall.remeasure (B.measureLaw r l.lift n.lift hr)
    (B.nonzero r l.lift n.lift hr) (C.measureLaw s l.lift n.lift hs) (C.nonzero s l.lift n.lift hs)
  rw [hl] at ha he
  rw [hn] at he
  have hx : D.RealizedAt (fun _ => d) C s σ cells χ ω α := ⟨l,n,ha,he,hd⟩
  have hd1 : d = 1 := (hx.vectorVolume_iff hs).mp (hc α (((labeling S).chamber _).subset hb))
  rw [hd1,one_smul] at eq
  exact eq

theorem OutwardSteps.splitMeasure_entry (h : D.OutwardSteps σ cells χ ω)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hn : ω ≠ 0)
    (B : EntryFrame S e) (E : EntryFrame j.pair f) (hs : s ≠ 0)
    (hm : j.lift.MovesEntries e f) :
    D.splitMeasure j = D.entryCorrection B s j • E.volume s j.lift := by
  have hq := h.walls hi hu hn B.bases hs
  have hc := h.unitRays hi hu hn (Classical.ofNonempty : RootBases S) one_ne_zero
  change (D.unitBases Classical.ofNonempty 1).labelMeasure 1 j = _
  rw [hq.measure_eq hs one_ne_zero hc,RootBases.labelMeasure_eq_rootVolume,
    B.volume_eq E s j.lift j.lift hm]
  rfl

end RootSpectrum

namespace PositionedComparison

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {t : S.ComplexDual}
  {A A' : j.lift.Operator (onZero π) t} (p : PositionedComparison π t a j A)
  (d : D.Detected (onZero π) a) (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary)
  (B : EntryFrame S e) (E : EntryFrame j.pair f) (hs : s ≠ 0) (hm : j.lift.MovesEntries e f)

include p d hi hu hs hm

theorem entry_measure :
    D.splitMeasure j = D.entryCorrection B s j • E.volume s j.lift := by
  obtain ⟨V,ξ,r,C⟩ := p.positions
  obtain ⟨μ,hμ⟩ := C.base.exists_haar
  obtain ⟨ℓ,hℓ⟩ := ((p.at_positions C μ hμ).comparison D d).form
  have hn : ℓ ≠ 0 := norm_ne_zero_iff.mp (hℓ ▸ one_ne_zero)
  have hn' : ℓ.toLinearMap ≠ 0 := fun h => hn (ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x)
  exact ((C.charts μ hμ).weighted d ℓ).splitMeasure_entry hi hu hn' B E hs hm

include E in
theorem entry_pos : 0 < D.entryCorrection B s j := by
  apply pos_iff_ne_zero.mpr
  intro hz
  apply (D.splitMeasure_spec j).2.1
  rw [p.entry_measure d hi hu B E hs hm,hz,zero_smul]

theorem entry_value_iff {I : j.lift.IntegralData}
    (hI : I.Matches (E.volume s j.lift) (D.entryMultiplier B s a j)) :
    I.HasValue (onZero π) t A' ↔ A' = A :=
  p.value_iff d ((IntegralData.matches_smul_iff (p.entry_pos d hi hu B E hs hm)
    (p.entry_measure d hi hu B E hs hm)).mpr hI)

theorem entry_value :
    ((d.realTrace j).entryData B E hs).HasValue (onZero π) t A :=
  (p.entry_value_iff d hi hu B E hs hm ((d.realTrace j).entryData B E hs).matches_self).mpr rfl

end PositionedComparison
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
