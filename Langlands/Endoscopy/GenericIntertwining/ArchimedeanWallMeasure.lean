import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallJacobian
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallQuotient
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

/-! # The measure law on the same-Levi wall quotient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines

open Langlands.RealReductive Langlands.Archimedean Langlands.QuotientIntegration
open _root_.MeasureTheory _root_.MeasureTheory.Measure

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {T : ParabolicPair L.zeroLevi}
  (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)

theorem right_translate (u : radical Q) :
    rightTranslate w.intersection u ∘ (h.quotientHomeo h' hw) =
      (h.quotientHomeo h' hw) ∘ (· * h.project u) := by
  funext n
  let x : radical Q := ⟨n.val.val, h.inner n.property⟩
  change Quotient.mk _ (x * u) = h.quotientHomeo h' hw (n * h.project u)
  rw [← h.quotientHomeo_project h' hw, map_mul, show h.project x = n from h.project_inner n]

include h in
theorem mem_outer_levi (m : Q.zeroLeviSubgroup) (Z : Q.splitPart) :
    m.val * Q.coverA (MonoidHom.id G) Z ∈ L.leviSubgroup := by
  obtain ⟨⟨X, Y⟩, rfl⟩ := h.sumEquiv.surjective Z
  obtain ⟨t, _, et⟩ := h.exists_inner_zero m
  rw [← et, h.exp_sumEquiv, L.coverA_id, ← L.coe_splitPartExp]
  exact L.leviSubgroup.mul_mem t.val.property.1
    (L.leviSubgroup.mul_mem (T.splitPartExp X).val.property.1 (L.splitPartExp Y).property)

include h in
theorem conj_factors (l : G) (hl : l ∈ L.leviSubgroup) (z : T.leviSubgroup)
    (hz : ∀ n : T.nilradicalSubgroup, (T.nilradicalConj z n).val.val = l * n.val.val * l⁻¹)
    (u : radical Q) : ∃ v : radical Q, v.val = l * u.val * l⁻¹ ∧
      T.nilradicalConj z (h.project u) = h.project v := by
  obtain ⟨n, hn, he⟩ := h.project_factors u
  let y := T.nilradicalConj z (h.project u)
  have hn' := L.conj_mem_nilradicalSubgroup hl hn
  let v : radical Q := ⟨_, (radical Q).mul_mem (h.inner y.property) (h.outer hn')⟩
  refine ⟨v, ?_, ?_⟩
  · change (T.nilradicalConj z (h.project u)).val.val * (l * n * l⁻¹) = _
    rw [hz, ← he]
    group
  · apply Subtype.ext
    apply Subtype.ext
    rw [h.project_val v]
    exact (L.inducingLevi_eq (s := Subgroup.inclusion h.le_inducing v) y.val.property.1 hn' rfl).symm

variable [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  (μ₀ : Measure T.nilradicalSubgroup) [IsHaarMeasure μ₀]

/-- Push inner Haar measure to the wall quotient. -/
def quotientMeasure (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)
    (μ₀ : Measure T.nilradicalSubgroup) : Measure w.domain :=
  μ₀.map (h.quotientHomeo h' hw)

theorem finiteOnCompacts : IsFiniteMeasureOnCompacts (h.quotientMeasure h' hw μ₀) :=
  IsFiniteMeasureOnCompacts.map μ₀ (h.quotientHomeo h' hw)

set_option maxHeartbeats 600000 in
theorem measureLaw : w.MeasureLaw (h.quotientMeasure h' hw μ₀) where
  right u := by
    let : IsMulRightInvariant μ₀ := T.isMulRightInvariant_nilradical μ₀
    have hf := (h.quotientHomeo h' hw).measurable
    have hg := (rightTranslate w.intersection u).measurable
    refine ⟨hg, ?_⟩
    rw [quotientMeasure, Measure.map_map hg hf, h.right_translate h' hw,
      ← Measure.map_map hf (measurable_mul_const (h.project u)), map_mul_right_eq_self]
  conj m Z := by
    obtain ⟨z, hz, he⟩ := h.jacobian h' hw μ₀ m Z
    let e := h.quotientHomeo h' hw
    let c := T.nilradicalConj z
    let φ := e ∘ c ∘ e.symm
    have hc : Measurable c := c.continuous.measurable
    have hp : Measurable φ := e.measurable.comp (hc.comp e.symm.measurable)
    refine ⟨φ, hp, ?_, ?_⟩
    · intro u
      obtain ⟨v, hv, ep⟩ := h.conj_factors _ (h.mem_outer_levi m Z) z hz u
      refine ⟨v, hv, ?_⟩
      change h.quotientHomeo h' hw (T.nilradicalConj z (h.project u)) = _
      rw [ep, h.quotientHomeo_project h' hw]
    · have ec : φ ∘ e = e ∘ c := by funext n; simp [φ]
      change (μ₀.map e).map φ = _ • μ₀.map e
      rw [Measure.map_map hp e.measurable, ec, ← Measure.map_map e.measurable hc,
        show μ₀.map c = _ from he, Measure.map_smul _ e.measurable.aemeasurable]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines
