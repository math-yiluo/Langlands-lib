import Langlands.Covering.KazhdanPatterson.BruhatUnipotentCocycleStatement

/-! # Proof of the unipotent Bruhat cocycle identities

The Bruhat section satisfies `s (a * g) = s a * s g` and `s (g * a) = s g * s a` for an
upper-unipotent `a` (`BruhatLiftData.sectionMap_mul_unipotent_left` and
`BruhatLiftData.sectionMap_mul_unipotent_right`, with `BruhatLiftData.sectionMap_unipotent`),
so the factor `s g * s a * (s (g * a))⁻¹` and its mirror image are trivial. This gives
Banks–Levy–Sepanski, Proposition 4(a). Parts (b) and (c) follow from (a) and the normalized
cocycle identity `CentralTwoCocycle.identity`. -/

namespace Langlands.KazhdanPatterson

universe u v

/-- Banks–Levy–Sepanski, §2, Proposition 4(a)–(c): the factor cocycle of the Bruhat section is
trivial when one argument is upper unipotent, invariant under upper-unipotent translation on the
outer sides, and lets an upper-unipotent element move between its two arguments. -/
theorem bruhatUnipotentCocycle : BruhatUnipotentCocycleStatement.{u, v} := by
  intro F _ W _ m A _ q L ρ hq
  let σ := L.factorCocycle ρ hq
  -- Part (a): the section is multiplicative when one factor is upper unipotent.
  have hzero (g : Matrix.SpecialLinearGroup (Fin m) F) (a : slUpperUnipotent m F) :
      σ (g, a.val) = 1 ∧ σ (a.val, g) = 1 := by
    constructor
    · change ρ (L.sectionMap.factorKernel g a.val) = 1
      rw [← map_one ρ]
      congr 1
      apply Subtype.ext
      change L.sectionMap g * L.sectionMap a.val * (L.sectionMap (g * a.val))⁻¹ = 1
      rw [L.sectionMap_unipotent, L.sectionMap_mul_unipotent_right, mul_inv_cancel]
    · change ρ (L.sectionMap.factorKernel a.val g) = 1
      rw [← map_one ρ]
      congr 1
      apply Subtype.ext
      change L.sectionMap a.val * L.sectionMap g * (L.sectionMap (a.val * g))⁻¹ = 1
      rw [L.sectionMap_unipotent, L.sectionMap_mul_unipotent_left, mul_inv_cancel]
  refine ⟨hzero, ?_, ?_⟩
  · -- Part (b): the cocycle identity at `(a, g, h * b)` and at `(g, h, b)`.
    intro a b g h
    have hl := σ.identity a.val g (h * b.val)
    have hr := σ.identity g h b.val
    simp only [(hzero _ a).2, mul_one] at hl
    simp only [(hzero _ b).1, one_mul] at hr
    exact hl.trans hr.symm
  · -- Part (c): the cocycle identity at `(g, a, h)`.
    intro a g h
    have he := σ.identity g a.val h
    simp only [(hzero _ a).1, (hzero _ a).2, mul_one, one_mul] at he
    exact he

end Langlands.KazhdanPatterson
