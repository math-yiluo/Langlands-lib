import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRescale

/-! # Change of additive character in the root integrals -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.LocalFactor.Archimedean MeasureTheory Module
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

namespace RootBases

variable (B : RootBases S) (a : WeylLift S P) (b : WeylLift S Q) (w : WeylLift P Q)

/-- A scalar change per real coordinate contributes one power per inversion
dimension, including all root multiplicities. -/
theorem rootVolume_mul [MeasurableSpace w.domain] [BorelSpace w.domain] (r s : ℝ≥0) :
    B.rootVolume (r * s) b w = ENNReal.ofReal ((r : ℝ) ^ finrank ℝ w.reverseSpace) •
      B.rootVolume s b w := by
  let : MeasurableSpace w.reverseSpace := borel _
  let : BorelSpace w.reverseSpace := ⟨rfl⟩
  rw [rootVolume, mul_pow, ← smul_smul, Measure.map_smul _ w.expDomain.measurable.aemeasurable,
    ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  rfl

include B a b in
/-- Cartan transport of a basis identifies the two real dimensions. -/
theorem finrank_wall {L : ParabolicPair R} {T : ParabolicPair L.zeroLevi}
    (h : Wall.Refines Q L T) (h' : Wall.Refines P L T.oppositePair) (hw : w.rep = 1) :
    finrank ℝ w.reverseSpace = finrank ℝ w.inverseLift.reverseSpace := by
  let e := h'.inversionBasis h.twice (Wall.Refines.inverse_rep hw)
    (Wall.cartanBasis T (B.wallBasis b h h' hw))
  simpa using Fintype.card_congr (e.indexEquiv (B.inversionBasis a w.inverseLift))

end RootBases

namespace RootSpectrum

variable (D : RootSpectrum S)

/-- Standardize the additive character in each block without changing the axes. -/
def standard : RootSpectrum S where
  axis := D.axis
  blocks α := (D.blocks α).standard
  nonzero := D.nonzero
  axis_neg := D.axis_neg
  blocks_neg α ha := by
    simp only [D.blocks_neg α ha, WallSpectrum.standard, WallSpectrum.dual, List.map_map,
      Function.comp_def, WallBlock.standard_dual]

/-- Comparison of the self-dual volume ratio from the graded data with the
coordinate scale on the unipotent radical, only at a single crossing. -/
def VolumeMatch (r : ℝ≥0) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    (D.blocks α).volumeRatio = (r : ℝ) ^
      finrank ℝ ((chamber X).lift.ratio (chamber Y).lift).reverseSpace

/-- Per real coordinate, relative to the standard real character. -/
def realScale (a : ℝˣ) : ℝ≥0 := ⟨Real.sqrt |a.val|, Real.sqrt_nonneg _⟩

/-- Per real coordinate, relative to the standard complex character. -/
def complexScale (a : ℂˣ) : ℝ≥0 := ⟨Real.sqrt ‖a.val‖, Real.sqrt_nonneg _⟩

theorem realScale_pos (a : ℝˣ) : 0 < realScale a :=
  Real.sqrt_pos.mpr (abs_pos.mpr a.ne_zero)

theorem complexScale_pos (a : ℂˣ) : 0 < complexScale a :=
  Real.sqrt_pos.mpr (norm_pos_iff.mpr a.ne_zero)

theorem real_match (a : ℝˣ) {n : ℕ} {E : WallSpectrum} {c : ℝ≥0} {hc : 0 < c}
    {xs : List (ℕ+ × RealBlocks)} (he : E = WallSpectrum.real a c hc xs)
    (hn : n = WallSpectrum.realDimension xs) : E.volumeRatio = (realScale a : ℝ) ^ n := by
  rw [he, hn, WallSpectrum.real_volumeRatio]
  rfl

theorem complex_match (a : ℂˣ) {n : ℕ} {E : WallSpectrum} {c : ℝ≥0} {hc : 0 < c}
    {xs : List (ℕ+ × ComplexBlocks)} (he : E = WallSpectrum.complex a c hc xs)
    (hn : n = 2 * WallSpectrum.complexDimension xs) : E.volumeRatio = (complexScale a : ℝ) ^ n := by
  rw [he, hn, WallSpectrum.complex_volumeRatio, pow_mul]
  exact congrArg (· ^ WallSpectrum.complexDimension xs) (Real.sq_sqrt (norm_nonneg a.val)).symm

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {B : RootBases S} {r s : ℝ≥0} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

/-- Transfer the two orders of every unnormalized wall test at once. -/
theorem changeCharacter (ht : D.TraceAxes) (hm : D.VolumeMatch r)
    (tests : D.standard.WallTests B s σ) : D.WallTests B (r * s) σ := by
  intro X Y α ha hw he
  let i := chamber X
  let j := chamber Y
  let w := i.lift.ratio j.lift
  have hrep := chamber_ratio_rep X Y
  obtain ⟨δ, hd, hδ⟩ := D.traceAxis ht i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hlost : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  have hn := inversions_nonempty (i := i) (j := j) ha hlost
  obtain ⟨L,T,h,h',-⟩ := Wall.exists_refinements hrep hd hn hδ
  have hdims := B.finrank_wall i.lift j.lift w h h' hrep
  have hvol := hm X Y α ha hw he
  obtain ⟨A,C,p,hp⟩ := tests X Y α ha hw he
  change WeylLift.LineTests A C (D.blocks α).standard (D.axisAt i α) p at hp
  change Wall.HasLineTests w (i.lift.act σ) (B.rootVolume (r*s) j.lift w)
    (B.rootVolume (r*s) i.lift w.inverseLift) (D.blocks α) (D.axisAt i α)
  rw [B.rootVolume_mul, B.rootVolume_mul, ← hdims, ← hvol]
  exact ⟨_,_,p,hp.changeCharacter⟩

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
