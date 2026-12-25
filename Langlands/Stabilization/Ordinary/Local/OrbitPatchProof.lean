import Langlands.Stabilization.Ordinary.Local.OrbitPatch
import Langlands.Stabilization.Ordinary.Local.CompactConjugationProof

/-! # One evaluation controls compact subgroup averages on a single orbit -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

section Patch

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {H : LocalTestData (Sum.inr v : Place F)} {i : H.I}
  {K : Subgroup (H.C i).points} {x a : (H.C i).points}

local notation "D" => orbitPatchSet (H := H) i K x

theorem mem_orbitPatchSet_self : x ∈ D :=
  ⟨1, 1, K.one_mem, by simp⟩

theorem orbitPatchSet_central (ha : a ∈ D) (z : H.Z) : H.embed i z * a ∈ D := by
  obtain ⟨w, k, hk, rfl⟩ := ha
  exact ⟨z * w, k, hk, by simp only [map_mul, mul_assoc]⟩

theorem orbitPatchSet_conj (ha : a ∈ D) {y : (H.C i).points} (hy : y ∈ K) :
    y⁻¹ * a * y ∈ D := by
  obtain ⟨z, k, hk, rfl⟩ := ha
  refine ⟨z, k * y, K.mul_mem hk hy, ?_⟩
  rw [← mul_assoc, (H.central i z y⁻¹).eq.symm, mul_inv_rev]
  simp only [mul_assoc]

theorem orbitPatchSet_of_conj {y : (H.C i).points} (hy : y ∈ K)
    (ha : y⁻¹ * a * y ∈ D) : a ∈ D := by
  simpa only [inv_inv, mul_inv_cancel_left, mul_assoc, mul_inv_cancel, mul_one]
    using orbitPatchSet_conj ha (K.inv_mem hy)

end Patch

/-- An invariant image of tests restricted to one patch lies in a single line. -/
theorem orbitPatch : OrbitPatchStatement.{u} := by
  classical
  intro F _ _ v H i _ K hK X hX x V _ _ q hq hzero
  let T := conjugateTest (H := H) i
  let D := orbitPatchSet (H := H) i K x
  let S := fun f : H.componentTests i => ∀ a ∈ X, a ∉ D → f.val a = 0
  let B := fun b : H.componentTests i => S b ∧ ∀ k ∈ K, T k b = b
  have avg (f : H.componentTests i) (hf : S f) : ∃ b, B b ∧ q b = q f := by
    obtain ⟨b, hb, hs, he⟩ := ((compactConjugation.{u} F v H i f).2.2.2 K hK).2
    refine ⟨b, ⟨?_, hb⟩, he V q (fun k hk => hq k hk f)⟩
    intro a ha hn
    apply hs
    intro k hk
    exact hf _ (hX k hk a ha) (fun h => hn (orbitPatchSet_of_conj hk h))
  have kill (b : H.componentTests i) (hb : B b) (hx : b.val x = 0) : q b = 0 := by
    apply hzero
    intro a ha
    by_cases hd : a ∈ D
    · obtain ⟨z, k, hk, rfl⟩ := hd
      have he : b.val (k⁻¹ * x * k) = b.val x :=
        congrArg (fun g : H.componentTests i => g.val x) (hb.2 k hk)
      rw [b.property.2.1, he, hx, mul_zero]
    · exact hb.1 a ha hd
  by_cases h : ∃ b, B b ∧ b.val x ≠ 0
  · obtain ⟨b, hb, hx⟩ := h
    refine ⟨q b, fun f hf => ?_⟩
    obtain ⟨g, hg, hgf⟩ := avg f hf
    let c := g.val x / b.val x
    have hd : B (g - c • b) := by
      constructor
      · intro a ha hn
        change g.val a - c * b.val a = 0
        rw [hg.1 a ha hn, hb.1 a ha hn, mul_zero, sub_zero]
      · intro k hk
        rw [map_sub, map_smul, hg.2 k hk, hb.2 k hk]
    have he := kill _ hd (show g.val x - c * b.val x = 0 from
      sub_eq_zero.mpr (div_mul_cancel₀ _ hx).symm)
    rw [map_sub, map_smul, hgf] at he
    exact ⟨c, sub_eq_zero.mp he⟩
  · refine ⟨0, fun f hf => ?_⟩
    obtain ⟨g, hg, hgf⟩ := avg f hf
    have hx : g.val x = 0 := by_contra fun hn => h ⟨g, hg, hn⟩
    exact ⟨0, by rw [← hgf, kill g hg hx, zero_smul]⟩

end Langlands.Stabilization.Ordinary.Local
