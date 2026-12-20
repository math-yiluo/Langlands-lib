import Langlands.Endoscopy.Tempered.ZeroExtensionCompatibilityStatement
import Langlands.Endoscopy.Tempered.WeylRestrictionProof

/-! # A normalized self-map on the summand supported on the open subgroup -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Filter MeasureTheory GenericIntertwining
open scoped _root_.Topology

universe g v t

/-- Extension by zero from the open subgroup `H` intertwines the two normalized self-maps:
`weylRestriction` along the inclusion of `H` compares the values on `H`, and the same
comparison with the zero family shows that the values off `H` vanish. -/
theorem zeroExtensionCompatibility : ZeroExtensionCompatibilityStatement.{g, v, t} := by
  intro G _ _ _ _ H _ _ P Q w u e _ _ hrep hN _ _ μ ν q hμ hq V _ _ X _ _ π σ R T K L s S r
    hS hsS h0S hr hP hQ hσ hcof hKL hlift p j hp hj hzero A B hAB
  -- Extension by zero carries a family flat for `L` on `H` to a family flat for `K` on `G`.
  have hflat : ∀ a : ∀ z, Q.sections (σ z), Flat Q L σ a →
      Flat P K π (fun z => j z (a z)) := by
    intro a ha z k hk
    by_cases hkH : k ∈ H
    · apply p.injective
      exact (hj z (a z) ⟨k, hkH⟩).trans
        ((ha z ⟨k, hkH⟩ (hKL (Subgroup.mem_subgroupOf.mpr hk))).trans
          (hj 0 (a 0) ⟨k, hkH⟩).symm)
    · change P.eval (π z) (j z (a z)) k = P.eval (π 0) (j 0 (a 0)) k
      rw [hzero z (a z) k hkH, hzero 0 (a 0) k hkH]
  -- The restriction statement along the inclusion of `H`, for the self-maps.
  have hself : ∀ (a b : ∀ z, Q.sections (σ z)) (x : G) (y : H), Flat Q L σ a →
      Flat Q L σ b →
      (∀ z (n : H), p (P.eval (π z) (j z (a z)) ((n : G) * x)) =
        Q.eval (σ z) (b z) (n * y)) →
      p (P.eval (π 0) (w.selfMap (π 0) (R 0) A (j 0 (a 0))) x) =
        Q.eval (σ 0) (u.selfMap (σ 0) (T 0) B (b 0)) y := by
    intro a b x y ha hb hab
    exact (weylRestriction P Q w u H.subtype e hrep hN μ ν q hμ hq π σ R T K L s S r
      hS hsS h0S hr hP hQ hσ hcof p.toLinearMap hp (fun z => j z (a z)) b x y
      (hflat a ha) hb (Eventually.of_forall hab)).2 A B p.toLinearMap (LinearMap.ext hAB)
  apply LinearMap.ext
  intro a₀
  obtain ⟨a, rfl, ha⟩ := hlift a₀
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change P.eval (π 0) (w.selfMap (π 0) (R 0) A (j 0 (a 0))) x =
    P.eval (π 0) (j 0 (u.selfMap (σ 0) (T 0) B (a 0))) x
  apply p.injective
  by_cases hx : x ∈ H
  · -- On `H`, compare the section with its extension at the same point.
    have h := hself a a x ⟨x, hx⟩ ha ha (fun z n => hj z (a z) (n * ⟨x, hx⟩))
    exact h.trans (hj 0 _ ⟨x, hx⟩).symm
  · -- Off `H`, the whole coset `H x` misses `H`; compare with the zero family.
    have hoff : ∀ n : H, (n : G) * x ∉ H := by
      intro n hn
      apply hx
      simpa using H.mul_mem (H.inv_mem n.property) hn
    have h := hself a (fun _ => 0) x 1 ha (fun _ _ _ => rfl) (by
      intro z n
      rw [hzero z (a z) _ (hoff n), map_zero]
      rfl)
    have h0 : Q.eval (σ 0) (u.selfMap (σ 0) (T 0) B 0) 1 = 0 := by
      rw [map_zero]
      rfl
    rw [hzero 0 _ x hx, map_zero, h, h0]

end Langlands.Endoscopy.Tempered
