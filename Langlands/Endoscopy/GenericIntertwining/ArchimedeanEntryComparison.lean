import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryVolume

/-! # Split Whittaker normalization for a signed entry frame -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum

open Langlands.RealReductive Langlands.Analysis.Meromorphic _root_.MeasureTheory Module Set
open WeylLift WeylLift.CompactLabel Component
open scoped NNReal Manifold

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {D : RootSpectrum S} {j : CompactLabel S}
  {J K : Type*} {e : J → Dual ℝ 𝔸} {f : K → Dual ℝ 𝔸}
  (A : EntryFrame S e) (E : EntryFrame j.pair f) {s : ℝ≥0} (hs : s ≠ 0)
  (hm : j.lift.MovesEntries e f) {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} (τ : D.RealTrace a c hc j)

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

/-- Correction to the multiplier when the integration measure uses target entries
transported from the signed coordinates of `A`. -/
def entryCorrection (D : RootSpectrum S) (A : EntryFrame S e) (s : ℝ≥0) (j : CompactLabel S) : ℝ≥0 :=
  ∏ α ∈ (labeling S).crossings (baseLabel S) j, D.volumeScale A.bases s α

/-- Integral data with the target frame's volume and the corrected multiplier. -/
def RealTrace.entryData (τ : D.RealTrace a c hc j) (A : EntryFrame S e) (E : EntryFrame j.pair f)
    {s : ℝ≥0} (hs : s ≠ 0) : j.lift.IntegralData where
  measure := E.volume s j.lift
  law := (E.laws s j.lift hs).1
  finite := (E.laws s j.lift hs).2.2.2
  scalar := fun z => ((D.entryCorrection A s j : ℝ) : ℂ) * D.groundProduct a c hc j z
  domain := D.multiplier.domain (baseLabel S) j
  mero := by
    have hf := (isMeromorphicOn_const ((D.entryCorrection A s j : ℝ) : ℂ)).mul τ.groundMero
    exact hf.restrict_domain τ.groundMero.1 τ.groundMero.2.1 (fun z hz => ⟨mem_univ z, hz⟩)

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U}

namespace SplitCharts

variable {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
  (h : D.SplitCharts σ cells χ ω)

include h hs hm

theorem splitMeasure_entry : D.splitMeasure j = D.entryCorrection A s j • E.volume s j.lift := by
  rw [(h.walls A.bases hs).splitMeasure_eq hs, RootBases.labelMeasure_eq_rootVolume,
    A.volume_eq E s j.lift j.lift hm]
  rfl

include E in
theorem entryCorrection_pos : 0 < D.entryCorrection A s j := by
  apply pos_iff_ne_zero.mpr
  intro hz
  apply (D.splitMeasure_spec j).2.1
  rw [h.splitMeasure_entry A E hs hm, hz, zero_smul]

theorem matches_entry {I : j.lift.IntegralData} {g : S.ComplexDual → ℂ} :
    I.Matches (D.splitMeasure j) g ↔ I.Matches (E.volume s j.lift)
      (fun z => ((D.entryCorrection A s j : ℝ) : ℂ) * g z) :=
  IntegralData.matches_smul_iff (h.entryCorrection_pos A E hs hm) (h.splitMeasure_entry A E hs hm)

theorem entry_normalizes_iff {x : S.ComplexDual} {N : j.lift.MeromorphicFamily σ x} :
    (τ.entryData A E hs).Normalizes N ↔ τ.splitData.Normalizes N := by
  have ht := h.matches_entry A E hs hm (g := D.groundProduct a c hc j) (I := τ.splitData)
  have he := h.matches_entry A E hs hm (g := D.groundProduct a c hc j) (I := τ.entryData A E hs)
  exact ⟨fun hn => (ht.mp τ.splitData.matches_self).normalizes (hc := (τ.entryData A E hs).mero) hn,
    fun hn => (he.mpr (τ.entryData A E hs).matches_self).normalizes (hc := τ.groundMero) hn⟩

end SplitCharts

namespace SplitPresentation

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  {B : RootBases S} {r : ℝ≥0} {q : Dual ℝ S.splitPart → ℝ≥0}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)

include p hm

theorem exists_entry : ∃ N : j.lift.MeromorphicFamily (onZero π) 0,
    (τ.entryData A E hs).Normalizes N := by
  obtain ⟨N,hN⟩ := p.exists_smooth_split τ
  exact ⟨N,(p.walls.charts.entry_normalizes_iff A E hs hm τ).mpr hN⟩

variable [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {x t : S.ComplexDual}
  {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
  (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ) (hr : LeviSymmetry π ℓ j)
  (k : ℂˣ)

include τ h d hr hs

theorem whittaker_iff_entryCorrection
    (hN : N.ByIntegral (E.volume s j.lift) (fun z => (k : ℂ) * D.groundProduct a c hc j z))
    (e₀ : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) ↔
      ((D.entryCorrection A s j : ℝ) : ℂ) = (k : ℂ) := by
  have hv := p.walls.charts.splitMeasure_entry A E hs hm
  rw [← p.walls.charts.unitMeasure_eq B p.scale j] at hv
  have hq := IntegralComparison.rescale (p.unitGroundComparison τ h d hr)
    (k := (k : ℂ)⁻¹) d.imaginary (p.walls.charts.entryCorrection_pos A E hs hm) hv
    (f := fun z => (k : ℂ) * D.groundProduct a c hc j z)
    (fun z => (inv_mul_cancel_left₀ k.ne_zero _).symm) hN
  rw [hq.whittaker_iff e₀ e', one_mul, inv_mul_eq_one₀ k.ne_zero, eq_comm]

theorem exceptional_iff_entryCorrection
    (hN : N.ByIntegral (E.volume s j.lift) (fun z => (k : ℂ) * D.groundProduct a c hc j z))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e₀ : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) ↔
      ((D.entryCorrection A s j : ℝ) : ℂ) = (k : ℂ) :=
  p.whittaker_iff_entryCorrection A E hs hm τ h d hr k hN
    ((p.translations _ _ he).left_entire he hε e₀) e'

end SplitPresentation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum
