import Langlands.Endoscopy.ArthurExtensionStatement

/-! # Normalizing a twisted equivalence on the Whittaker line -/

namespace Langlands.Endoscopy
open Whittaker

/-- Normalize the supplied equivalence by its action on the Whittaker line.
The product of any two normalized operators is the identity. -/
theorem whittakerNormalization : WhittakerNormalizationStatement := by
  intro G _ k _ V _ _ θ hθ I N χ hχ Ω hΩ hline S hS hscalar
  let pull : functionals N χ I :=
    ⟨Ω.val.comp S.toLinearMap, by
      intro n x
      obtain ⟨m, hm, hmn⟩ := hχ n
      change Ω.val (S (I n.val x)) = (χ n : k) * Ω.val (S x)
      rw [hS, hm, Ω.property m, hmn]⟩
  obtain ⟨a, ha⟩ := hline pull
  have hpull (x : V) : Ω.val (S x) = a • Ω.val x :=
    congrArg (fun ℓ : functionals N χ I => ℓ.val x) ha
  have ha0 : a ≠ 0 := by
    intro hz
    apply hΩ
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := S.surjective y
    change Ω.val (S x) = 0
    rw [hpull, hz, zero_smul]
  let T : WhittakerTwist θ I Ω :=
    { op := S.trans (LinearEquiv.smulOfNeZero k V a⁻¹ (inv_ne_zero ha0))
      nonzero := hΩ
      intertwine := by
        intro g x
        change a⁻¹ • S (I g x) = I (θ g) (a⁻¹ • S x)
        rw [hS, map_smul]
      normalized := by
        intro x
        change Ω.val (a⁻¹ • S x) = Ω.val x
        rw [map_smul, hpull, inv_smul_smul₀ ha0] }
  have fixes (ℓ : functionals N χ I) (x : V) : ℓ.val (T.op x) = ℓ.val x := by
    obtain ⟨b, rfl⟩ := hline ℓ
    change b • Ω.val (T.op x) = b • Ω.val x
    rw [T.normalized]
  have product (ℓ : functionals N χ I) (U : WhittakerTwist θ I ℓ) :
      ∀ x, U.op (T.op x) = x := by
    obtain ⟨c, hc⟩ := hscalar (T.op.trans U.op) (by
      intro g x
      change U.op (T.op (I g x)) = I g (U.op (T.op x))
      rw [T.intertwine, U.intertwine, hθ])
    change ∀ x, U.op (T.op x) = c • x at hc
    have hex : ∃ x, ℓ.val x ≠ 0 := by
      by_contra! h
      exact U.nonzero (Subtype.ext (LinearMap.ext h))
    obtain ⟨y, hy⟩ := hex
    have hc1 : c = 1 := by
      apply mul_right_cancel₀ hy
      rw [one_mul, ← smul_eq_mul, ← map_smul, ← hc, U.normalized, fixes]
    intro x
    rw [hc, hc1, one_smul]
  have hinv : Function.Involutive T.op := product Ω T
  refine ⟨T, hinv, ?_⟩
  intro ℓ U
  apply LinearEquiv.ext
  intro x
  simpa only [hinv x] using product ℓ U (T.op x)

end Langlands.Endoscopy
