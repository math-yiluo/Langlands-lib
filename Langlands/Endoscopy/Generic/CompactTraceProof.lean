import Langlands.Endoscopy.Generic.CompactTrace
import Langlands.Endoscopy.Generic.CompactApproximationProof

/-! # Computing the compact trace by a rank-one operator -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter Whittaker Hecke
open scoped Classical

universe g v

private theorem traceOnLine {V : Type v} [AddCommGroup V] [Module ℂ V]
    (T : finiteRankEnd V) (W : Submodule ℂ V) (Ω : Module.Dual ℂ V)
    (hT : ∀ v, T.val v ∈ W) (hΩ : ∀ v ∈ W, Ω v = 0 → v = 0)
    (w : V) (hw : w ∈ W) (hone : Ω w = 1) :
    FiniteRankEnd.trace T = Ω (T.val w) := by
  have eq : T = FiniteRankEnd.rankOne (Ω.comp T.val) w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rw [FiniteRankEnd.rankOne_apply, LinearMap.comp_apply]
    apply sub_eq_zero.mp
    apply hΩ _ (W.sub_mem (hT v) (W.smul_mem _ hw))
    rw [map_sub, map_smul, smul_eq_mul, hone, mul_one, sub_self]
  exact (congrArg FiniteRankEnd.trace eq).trans (FiniteRankEnd.trace_rankOne _ _)

theorem compactTrace : CompactTraceStatement.{g,v} := by
  intro G _ _ _ _ _ _ _ _ μ _ _ V _ _ ρ hρ U χ C A s ha hs hm hA hstable
  obtain ⟨hrange, hfix, hsep, hrec⟩ := compactApproximation μ ρ hρ.1 U χ C ha hs
  let T (n : ℕ) : finiteRankEnd V :=
    ⟨(Character.finiteRankIntegratedAction μ ρ hρ (C n).f).val.comp A,
      (Character.finiteRankIntegratedAction μ ρ hρ (C n).f).property.comp_right A⟩
  have hT (n : ℕ) (v : V) : (T n).val v ∈ (C n).space ρ := hrange n (A v)
  by_cases h : Nontrivial (functionals U χ ρ)
  · obtain ⟨Ω, hΩ⟩ := exists_ne (0 : functionals U χ ρ)
    have hne : Ω.val ≠ 0 := fun e => hΩ (Subtype.ext e)
    have hex : ∃ w, Ω.val w ≠ 0 := by
      by_contra! hz
      exact hne (LinearMap.ext hz)
    obtain ⟨w, hw⟩ := hex
    let w₀ := (Ω.val w)⁻¹ • w
    have hone : Ω.val w₀ = 1 := by
      unfold w₀
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    filter_upwards [hsep, hrec w₀, hstable] with n hn hr ht
    rw [ite_eq_left h]
    let x := integratedAction μ ρ hρ.1 (C n).f w₀
    have hx : x ∈ (C n).space ρ := hrange n w₀
    have hx' : Ω.val x = 1 := (hr Ω).trans hone
    have hfaith : ∀ v ∈ (C n).space ρ, Ω.val v = 0 → v = 0 := by
      intro v hv he
      apply hn v hv
      intro ℓ
      obtain ⟨b, rfl⟩ := hm Ω ℓ hne
      change b * Ω.val v = 0
      rw [he, mul_zero]
    have hAx : (T n).val x = A x := hfix n (A x) (ht x hx)
    change FiniteRankEnd.trace (T n) = s
    rw [traceOnLine (T n) _ Ω.val (hT n) hfaith x hx hx', hAx, hA, hx', mul_one]
  · have : Subsingleton (functionals U χ ρ) := not_nontrivial_iff_subsingleton.mp h
    filter_upwards [hsep] with n hn
    have he : T n = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      apply hn _ (hT n v)
      intro ℓ
      rw [Subsingleton.elim ℓ 0]
      rfl
    rw [ite_eq_right h]
    change FiniteRankEnd.trace (T n) = 0
    rw [he, map_zero]

end Langlands.Endoscopy.Generic
