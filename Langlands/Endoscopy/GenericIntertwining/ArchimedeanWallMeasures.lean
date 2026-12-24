import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMeasure

/-! # Compatible forward and reverse measures for a single wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines

open Langlands.RealReductive Langlands.Archimedean
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private cartan_mem from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinement
open private oppositePair_oppositePair from
  Langlands.Representation.Archimedean.CoverOppositeModularIntegrability

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {T : ParabolicPair L.zeroLevi}
  (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)

private theorem cartan_back (n : T.oppositePair.nilradicalSubgroup) :
    L.zeroLevi.cartan n.val ∈ T.nilradicalSubgroup := by
  have hn := cartan_mem (T := T.oppositePair) n.property
  rw [oppositePair_oppositePair] at hn
  exact hn

/-- Cartan identifies the two inner radicals. -/
def cartanEquiv (T : ParabolicPair L.zeroLevi) :
    T.nilradicalSubgroup ≃ₜ* T.oppositePair.nilradicalSubgroup where
  toFun n := ⟨L.zeroLevi.cartan n.val, cartan_mem n.property⟩
  invFun n := ⟨L.zeroLevi.cartan n.val, cartan_back n⟩
  left_inv n := Subtype.ext (L.zeroLevi.cartan_cartan n.val)
  right_inv n := Subtype.ext (L.zeroLevi.cartan_cartan n.val)
  map_mul' n m := Subtype.ext (map_mul L.zeroLevi.cartan n.val m.val)
  continuous_toFun := (L.zeroLevi.continuous_cartan.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.zeroLevi.continuous_cartan.comp continuous_subtype_val).subtype_mk _

include h in
theorem twice : Refines Q L T.oppositePair.oppositePair := by
  rw [oppositePair_oppositePair]
  exact h

include hw in
theorem inverse_rep : w.inverseLift.rep = 1 := by simp [WeylLift.inverseLift, hw]

/-- Use Cartan before projection in the reverse direction. -/
def reverseHomeo (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1) :
    T.nilradicalSubgroup ≃ₜ w.inverseLift.domain :=
  (cartanEquiv T).toHomeomorph.trans (h'.quotientHomeo h.twice (inverse_rep hw))

variable [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  (μ₀ : Measure T.nilradicalSubgroup) [IsHaarMeasure μ₀]

/-- The reverse quotient measure obtained from the same inner Haar measure. -/
def reverseMeasure (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)
    (μ₀ : Measure T.nilradicalSubgroup) : Measure w.inverseLift.domain :=
  μ₀.map (h.reverseHomeo h' hw)

theorem finiteOnCompacts_reverse : IsFiniteMeasureOnCompacts (h.reverseMeasure h' hw μ₀) :=
  IsFiniteMeasureOnCompacts.map μ₀ (h.reverseHomeo h' hw)

omit [IsHaarMeasure μ₀] in
theorem reverseMeasure_eq [MeasurableSpace T.oppositePair.nilradicalSubgroup]
    [BorelSpace T.oppositePair.nilradicalSubgroup] :
    h.reverseMeasure h' hw μ₀ =
      h'.quotientMeasure h.twice (inverse_rep hw) (μ₀.map (cartanEquiv T)) := by
  have hc : Measurable (cartanEquiv T) := (cartanEquiv T).continuous.measurable
  exact (Measure.map_map (μ := μ₀)
    (h'.quotientHomeo h.twice (inverse_rep hw)).measurable hc).symm

theorem measureLaw_reverse : w.inverseLift.MeasureLaw (h.reverseMeasure h' hw μ₀) := by
  let := borel T.oppositePair.nilradicalSubgroup
  let : BorelSpace T.oppositePair.nilradicalSubgroup := ⟨rfl⟩
  rw [h.reverseMeasure_eq h' hw]
  exact h'.measureLaw h.twice (inverse_rep hw) (μ₀.map (cartanEquiv T))

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {H : P.splitPart}

omit [IsHaarMeasure μ₀] in
theorem measuredChart (hH : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸)) :
    (h.chart h' hw hH).Coordinates μ₀ (h.quotientMeasure h' hw μ₀) (h.reverseMeasure h' hw μ₀) :=
  h.coordinates h' hw hH ⟨(h.quotientHomeo h' hw).measurable, rfl⟩
    ⟨(h.reverseHomeo h' hw).measurable, rfl⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines
