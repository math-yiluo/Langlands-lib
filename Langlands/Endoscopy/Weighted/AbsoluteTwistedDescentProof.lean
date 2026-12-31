import Langlands.Endoscopy.Weighted.AbsoluteTwistedDescent
import Langlands.Endoscopy.Weighted.DiagramMatchingClassesProof

/-! # Comparing the absolute factor on every contributing diagram -/

namespace Langlands.Endoscopy.Weighted.Unramified
open PinnedLevi DiagramUnramifiedCharts
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] affineGroup PinnedField.topology

universe v w' a b d s

set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transfer from the actual group diagram to the refined covering orbit,
including the two evaluations at the integral and ramified data. -/
theorem absoluteTwistedDescent : AbsoluteTwistedDescentStatement.{v, w', a, b, d, s} := by
  intro F _ _ _ _ _ D Q G _ X B U m V T E n J _ q I K C Z hp row S W hn A R γ₀ Δ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ hc
    obtain ⟨⟨y, x⟩, a, ha⟩ := Z.exists_source hp row S hc
    exact ⟨y, x, a, ha⟩
  · intro y x
    -- Obtain the diagram at the source before imposing any integral position.
    obtain ⟨k, hk⟩ := S.diagram_source ⟨y, x⟩
    let δ : Δ := ⟨I.geometric C.O (S.source ⟨y, x⟩), (Z.frames hp).joins k _ _ hk⟩
    have hδ : Z.leviPoint q hp δ = S.source ⟨y, x⟩ := by
      apply LeviRealization.geometric_injective (Z.frames hp).model
      exact (Z.leviPoint_spec q hp δ).1
    have h : Z.absoluteFactor q hp δ = S.sourceFactor ⟨y, x⟩ := by
      dsimp only [GeometricTarget.absoluteFactor]
      rw [hδ]
      rfl
    refine ⟨δ, hδ, h.trans ((R y).read.source_product x), h.trans ((R y).read.corrected x), ?_⟩
    intro c
    rw [h]
    exact ((A y).shifted.groupTerm_eq W.ω W.character.restrict ⟨x, c⟩).symm.trans
      ((R y).groupTerm ⟨x, c⟩)
  · intro y x c L t
    exact ⟨rfl, ((R y).same_point W hn ⟨x, c⟩).1, fun δ a ha =>
      (Z.compare hp row S W hn (A y) (R y) δ a ⟨x, c⟩ ha).1⟩
  · intro N δ k hk
    exact N.absoluteFactor_eq δ k hk
  · intro norms lifts jordan pos roots y N hcal
    -- The base Lie point supplies a source index for the regular fibre.
    obtain ⟨x, _⟩ := (A y).row.reps.covers _ (A y).shift.base_mem
    obtain ⟨k, hk⟩ := S.diagram_source ⟨y, x⟩
    obtain ⟨f⟩ := Z.regular γ₀ ⟨k, _, hk⟩
    obtain ⟨match₀, _⟩ := GeometricTarget.BarredRoots.exists_matching hp row
      diagramMatchingClasses norms pos f roots
    let H : HyperspecialRow I K q := ⟨C, Z, hp, norms, lifts, jordan, pos, match₀⟩
    exact ⟨hcal.one H, fun u c => ⟨hcal.correction_iff H W hn u c,
      fun hu => hcal.corrected_of_unramified H W hn hu u c⟩⟩
  · intro p s₀ he jordan charts hr
    have hc := fun y => (charts y).pin.chamber
    have hm := fun y => (charts y).neutral he
    refine ⟨ExponentialPosition.FullTransfer.zero_of_inertia A R hc hr hm W hn, ?_⟩
    intro y χ
    refine ⟨(R y).detects (hc y) (hr y) (hm y), ?_⟩
    intro z
    obtain ⟨e, heq⟩ := (R y).permutes W hn z
    refine ⟨e, fun c => ⟨(heq c).1, (heq c).2.1, ?_⟩⟩
    intro δ δ' a a' ha ha'
    -- Each endpoint can use its own diagram and its own move.
    rw [Z.weighted_eq hp row S W hn (A y) δ' a' (e c) ha',
      Z.weighted_eq hp row S W hn (A y) δ a c ha]
    exact (heq c).2.2

end Langlands.Endoscopy.Weighted.Unramified
