import Langlands.Stabilization.Global.HeckeRegroup

/-! # Proof of the radius decomposition of a semi-finite adelic trace -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup

universe v w

/-- The shell sums of a semi-finite trace over nonnegative radii, their absolute
convergence and the inner sums over outside characters, and the compatibility of
the shell sums with subtraction of semi-finite coefficients. -/
theorem heckeRegroup : HeckeRegroupStatement.{v,w} := by
  intro hU hL F _ _ G _ _ _ D K ram I S N a ha f
  -- Imaginary sizes are Euclidean norms of imaginary parts of Harish-Chandra parameters.
  have hnn : ∀ ν, 0 ≤ N.imaginarySize ν := by
    intro ν
    obtain ⟨H, n, bas, T, -, -, hν⟩ := N.spec
    obtain ⟨⟨Λ, hΛ⟩, hsize⟩ := hν ν
    rw [(hsize Λ hΛ).2]
    exact Real.sqrt_nonneg _
  -- At an admissible level the unit sum statement gives absolute summability of the
  -- traces at infinitesimal characters and the inner sums over outside characters.
  have habs : ∀ c : I → ℂ, S.IsSemiFinite N c →
      Summable (fun ν => ‖S.traceAt c ν f‖) ∧
      ∀ V, ram ⊆ V → IsUnitOff K.L V f.val →
        ∀ ν, HasSum (fun e => S.trace (S.part c V ν e) f) (S.traceAt c ν f) := by
    intro c hc
    obtain ⟨hev, hV⟩ := hU S N c hc f
    obtain ⟨V, hram, hunit⟩ := hev.exists
    obtain ⟨-, hpart, hnorm, -⟩ := hV V hram hunit
    refine ⟨?_, fun V' hram' hunit' ν => ((hV V' hram' hunit').2.1 ν).2⟩
    have key : ∀ ν, ∑' e, S.trace (S.part c V ν e) f = S.traceAt c ν f :=
      fun ν => (hpart ν).2.tsum_eq
    simp only [key] at hnorm
    exact hnorm
  obtain ⟨hsumA, hpartA⟩ := habs a ha
  -- Absolute summability restricts to every shell.
  have hshell : ∀ c : I → ℂ, Summable (fun ν => ‖S.traceAt c ν f‖) → ∀ t : ℝ,
      Summable (fun ν : Shell N t => ‖S.traceAt c ν.val f‖) :=
    fun c hc t => hc.subtype (fun ν => N.imaginarySize ν = t)
  refine ⟨hnn, ?_, fun t => ⟨hshell a hsumA t, fun V hram hunit => ?_, fun b hb => ?_⟩⟩
  · -- Sum over the fibres of the radius map to the nonnegative reals.
    let r : CanonicalInfinitesimalCharacter F G D.smooth → {t : ℝ // 0 ≤ t} :=
      fun ν => ⟨N.imaginarySize ν, hnn ν⟩
    have h := hsumA.of_norm.hasSum.tsum_fiberwise r
    have hfib : ∀ t : {t : ℝ // 0 ≤ t},
        piece S N a t.val f = ∑' ν : r ⁻¹' {t}, S.traceAt a ν f := by
      intro t
      let e : Shell N t.val ≃ r ⁻¹' {t} :=
        Equiv.subtypeEquivRight fun ν =>
          ⟨fun hν => show r ν = t from Subtype.ext hν,
            fun hν => congrArg Subtype.val (show r ν = t from hν)⟩
      exact e.tsum_eq (fun ν : r ⁻¹' {t} => S.traceAt a ν.val f)
    have hfun : (fun t : {t : ℝ // 0 ≤ t} => piece S N a t.val f) =
        fun t => ∑' ν : r ⁻¹' {t}, S.traceAt a ν f := funext hfib
    rw [hfun]
    exact h
  · -- On a shell, the inner sums over outside characters are the traces.
    refine ⟨fun ν => hpartA V hram hunit ν.val, ?_⟩
    have key : ∀ ν, ∑' e, S.trace (S.part a V ν e) f = S.traceAt a ν f :=
      fun ν => (hpartA V hram hunit ν).tsum_eq
    simp only [key]
    exact (hshell a hsumA t).of_norm.hasSum
  · -- Subtraction: the level sum statement for the pair `(a, b)` with weights `1, -1`.
    obtain ⟨hsumB, -⟩ := habs b hb
    obtain ⟨V, hram, hunit⟩ := (hU S N a ha f).1.exists
    let z : Bool → ℂ := fun j => if j then 1 else -1
    let c : Bool → I → ℂ := fun j => if j then a else b
    have hsf : ∀ j, S.IsSemiFinite N (c j) := by
      intro j
      cases j
      · exact hb
      · exact ha
    have hsf' : ∀ j, (S.atRam ∅).IsSemiFinite N (c j) := fun j =>
      { hermitian := (hsf j).hermitian
        real_bound := (hsf j).real_bound
        finite_labels := fun V hV => (hsf j).finite_labels V (by simpa using hV)
        finite_at_label := fun V hV => (hsf j).finite_at_label V (by simpa using hV)
        finite_at_types := (hsf j).finite_at_types
        absolute := (hsf j).absolute }
    have hbound : ∀ T : TestTypes D.K, ∃ R : ℝ, 0 < R ∧ ∀ j i, c j i ≠ 0 →
        (S.rep i).TraceOnTypes D.infiniteCompact T → N.realSize (S.infinitesimal i) ≤ R := by
      intro T
      obtain ⟨R₁, hR₁, h₁⟩ := ha.real_bound T
      obtain ⟨R₂, -, h₂⟩ := hb.real_bound T
      refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun j i hi hT => ?_⟩
      cases j
      · exact (h₂ i hi hT).trans (le_max_right _ _)
      · exact (h₁ i hi hT).trans (le_max_left _ _)
    obtain ⟨-, -, hlev⟩ := hL S N (fun _ : Bool => (∅ : Finset (FinitePlace F)))
      (fun _ => Finset.univ) z c hsf'
      (fun _ _ _ => ⟨fun _ => Finset.empty_subset _, fun _ => Finset.mem_univ _⟩)
      (fun _ _ _ _ _ _ => Finset.empty_subset _) hbound
    have hw : weightedFamily z c = a - b := by
      funext i
      simp [weightedFamily, z, c, tsum_fintype, sub_eq_add_neg]
    have htr := ((hlev V hram).2 f hunit).2.1
    have hpt : ∀ ν, S.traceAt (a - b) ν f = S.traceAt a ν f - S.traceAt b ν f := by
      intro ν
      rw [← hw, htr ν]
      simp [z, c, sub_eq_add_neg]
    simp only [piece, hpt]
    exact (hshell a hsumA t).of_norm.tsum_sub (hshell b hsumB t).of_norm

end Langlands.Stabilization.Global
