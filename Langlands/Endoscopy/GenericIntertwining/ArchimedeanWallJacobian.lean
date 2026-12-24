import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinement
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The Jacobian on the inner radical of two opposite refinements -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines

open Langlands.RealReductive Langlands.Archimedean
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private rho_of_same_nilradical from
  Langlands.Representation.RealReductive.ParabolicInductionCongruence

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {T : ParabolicPair L.zeroLevi}
  (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)

/-- Read the refined split coordinates on the ambient split component. -/
def sumEquiv : (T.splitPart × L.splitPart) ≃ₗ[ℝ] Q.splitPart :=
  (L.refinementSplitEquiv T).trans (LinearEquiv.ofEq _ _ h.split)

theorem coe_sumEquiv (X : T.splitPart) (Y : L.splitPart) :
    (h.sumEquiv (X, Y) : 𝔸) = (X : 𝔸) + Y := L.coe_refinementSplitEquiv T X Y

theorem rho_sumEquiv (X : T.splitPart) (Y : L.splitPart) :
    Q.rho (h.sumEquiv (X, Y)) = T.rho X + L.rho Y := by
  rw [← rho_of_same_nilradical h.split h.nil]
  exact L.rho_refinement T X Y

include hw h' in
theorem rho_difference (X : T.splitPart) (Y : L.splitPart) :
    P.rho (w.split (h.sumEquiv (X, Y))) - Q.rho (h.sumEquiv (X, Y)) = -(2 * T.rho X) := by
  have he : w.split (h.sumEquiv (X, Y)) = h'.sumEquiv (X, Y) := by
    apply Subtype.ext
    rw [w.split_eq_ad, hw, inv_one, R.ad_one, h.coe_sumEquiv, h'.coe_sumEquiv]
  rw [he, h.rho_sumEquiv, h'.rho_sumEquiv, T.rho_oppositePair]
  ring

theorem exp_sumEquiv (X : T.splitPart) (Y : L.splitPart) :
    Q.coverA (MonoidHom.id G) (h.sumEquiv (X, Y)) =
      (T.splitPartExp X).val.val * L.coverA (MonoidHom.id G) Y := by
  rw [L.coverA_id, ← L.coe_splitPartExp, ← L.coe_refinement_splitPartExp T, Q.coverA_id]
  rfl

include h in
theorem exists_inner_zero (m : Q.zeroLeviSubgroup) :
    ∃ t : T.leviSubgroup, t.val ∈ T.zeroLeviSubgroup ∧ t.val.val = m.val := by
  have hm := (SetLike.ext_iff.mp (ParabolicPair.zeroLeviSubgroup_eq_of_splitPart_eq h.split)
    m.val).mpr m.property
  rw [L.refinement_zeroLeviSubgroup_eq_map T] at hm
  obtain ⟨x, hx, he⟩ := hm
  exact ⟨⟨x, hx.1⟩, hx, he⟩

private theorem map_conj {A : ParabolicPair R} [MeasurableSpace A.nilradicalSubgroup]
    [BorelSpace A.nilradicalSubgroup] (μ : Measure A.nilradicalSubgroup) [IsHaarMeasure μ]
    (t : A.leviSubgroup) (ht : t.val ∈ A.zeroLeviSubgroup) (X : A.splitPart) :
    μ.map (A.nilradicalConj (t * A.splitPartExp X)) =
      ENNReal.ofReal (Real.exp (-(2 * A.rho X))) • μ := by
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : LocallyCompactSpace A.nilradicalSubgroup := A.isClosed_nilradicalSubgroup.locallyCompactSpace
  let : SecondCountableTopology A.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (A.nilradicalSubgroup : Set G)
  let := R.t2Space
  let e := (A.nilradicalConj (t * A.splitPartExp X)).toHomeomorph
  let : IsFiniteMeasureOnCompacts (μ.map e) := IsFiniteMeasureOnCompacts.map μ e
  let : Measure.Regular (ENNReal.ofReal (Real.exp (-(2 * A.rho X))) • μ) :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  change μ.map e = _
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [e.measurableEmbedding.integral_map, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have he (n : A.nilradicalSubgroup) : e n = A.nilradicalConj t (A.nilradicalConj (A.splitPartExp X) n) := by
    apply Subtype.ext
    change (A.nilradicalConj (t * A.splitPartExp X) n).val = _
    rw [A.coe_nilradicalConj, A.coe_nilradicalConj, A.coe_nilradicalConj, Subgroup.coe_mul]
    group
  simp_rw [he]
  rw [A.integral_nilradicalConj_splitPartExp μ X (fun n => f (A.nilradicalConj t n)),
    A.integral_nilradicalConj_of_mem_zeroLeviSubgroup μ t ht f]

include h h' hw in
set_option maxHeartbeats 600000 in
theorem jacobian [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
    (μ : Measure T.nilradicalSubgroup) [IsHaarMeasure μ] (m : Q.zeroLeviSubgroup) (Z : Q.splitPart) :
    let l := m.val * Q.coverA (MonoidHom.id G) Z
    ∃ z : T.leviSubgroup,
      (∀ n : T.nilradicalSubgroup, (T.nilradicalConj z n).val.val = l * n.val.val * l⁻¹) ∧
      μ.map (T.nilradicalConj z) = ENNReal.ofReal (Real.exp (P.rho (w.split Z) - Q.rho Z)) • μ := by
  obtain ⟨⟨X, Y⟩, rfl⟩ := h.sumEquiv.surjective Z
  obtain ⟨t, ht, et⟩ := h.exists_inner_zero m
  refine ⟨t * T.splitPartExp X, ?_, ?_⟩
  · intro n
    simp only [T.coe_nilradicalConj, Subgroup.coe_mul, Subgroup.coe_inv, et, h.exp_sumEquiv]
    have hc := L.commute_coverA_id n.val Y
    rw [← mul_assoc m.val, mul_assoc _ (L.coverA (MonoidHom.id G) Y) n.val.val, ← hc.eq]
    group
  · rw [h.rho_difference h' hw]
    exact map_conj μ t ht X

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines
