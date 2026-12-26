import Langlands.Stabilization.Global.HeckeBiInvariant

/-! # Proof of the linear pair and radius distributions on left fixed tests -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup HeckeBiInvariant

universe v w

/-- Linear forms on a submodule of tests for the traces of the pair parts and for
the shell pieces of a semi-finite trace; on tests fixed on the left by the outside
compact, the pair traces sum over outside characters to the trace at each
infinitesimal character, and the iterated sums on a shell, or the unordered sum
when it exists, give the shell piece. -/
theorem heckeBiInvariant : HeckeBiInvariantStatement.{v,w} := by
  intro ht hu hl hr F _ _ G _ _ _ D K ram I S N d hd W e he
  -- The trace at one infinitesimal character is a finite character sum, hence linear.
  have hT : ∀ ν : CanonicalInfinitesimalCharacter F G D.smooth,
      ∃ T : W →ₗ[ℂ] ℂ, ∀ f, T f = S.traceAt d ν (e f) := fun ν =>
    linear_character_sum S e he (S.infinitesimalPart d ν)
      (fun f => finite_traceAt S d ht hd.finite_at_types ν f)
  choose T hT using hT
  -- The trace of one pair part is a finite character sum, hence linear.
  have hP : ∀ (V : Finset (FinitePlace F)) (ν : CanonicalInfinitesimalCharacter F G D.smooth)
      (c : K.Character V), ∃ P : W →ₗ[ℂ] ℂ, ∀ f, P f = S.trace (S.part d V ν c) (e f) := by
    intro V ν c
    obtain ⟨P, hP⟩ := linear_character_sum S e he (S.part d V ν c)
      (fun f => finite_part S d ht hd.finite_at_types V ν c f)
    exact ⟨P, fun f => (hP f).trans (trace_part S d V ν c (e f)).symm⟩
  choose P hP using hP
  -- On each shell the traces at infinitesimal characters are absolutely summable.
  have hsum : ∀ (t : ℝ) (f : W), Summable (fun ν : Shell N t => T ν.val f) := by
    intro t f
    have h := ((hr hu hl S N d hd (e f)).2.2 t).1
    simp only [hT]
    exact h.of_norm
  -- The shell piece is a pointwise summable series of linear forms, hence linear.
  have hL : ∀ t : ℝ, ∃ L : W →ₗ[ℂ] ℂ, ∀ f, L f = piece S N d t (e f) := by
    intro t
    obtain ⟨L, hL⟩ := linear_series (fun ν : Shell N t => T ν.val) (hsum t)
    refine ⟨L, fun f => (hL f).trans ?_⟩
    simp only [hT, piece]
  choose L hL using hL
  refine ⟨L, P, hL, hP, fun V hV f hf => ?_⟩
  -- Sum over outside characters at a fixed infinitesimal character.
  have hc : ∀ ν, HasSum (fun c => P V ν c f) (S.traceAt d ν (e f)) := fun ν =>
    (sum_parts S d ht hd.finite_at_types hV ν (e f) hf).congr_fun fun c => hP V ν c f
  refine ⟨hc, fun t => ?_⟩
  have hinner : ∀ ν : Shell N t, ∑' c, P V ν.val c f = T ν.val f := fun ν =>
    (hc ν.val).tsum_eq.trans (hT ν.val f).symm
  have hLt : L t f = ∑' ν : Shell N t, T ν.val f := by
    rw [hL t f, piece]
    exact tsum_congr fun ν => (hT ν.val f).symm
  -- The iterated sum on the shell.
  have hshell : HasSum (fun ν : Shell N t => ∑' c, P V ν.val c f) (L t f) := by
    rw [hLt]
    exact (hsum t f).hasSum.congr_fun hinner
  refine ⟨hshell, ?_⟩
  -- The unordered sum over pairs, when it exists, agrees with the iterated sum.
  intro terms hs
  have h : ∑' p, terms p = L t f := hs.tsum_prod.trans hshell.tsum_eq
  rw [← h]
  exact hs.hasSum

end Langlands.Stabilization.Global
