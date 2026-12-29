import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerIndex

/-! # Counting the two composite kernels and their fibres -/

open Classical
namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z

namespace CentralizerSquare

private theorem ker_comp_card {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G →* H) (g : H →* K) (h : Function.Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  choose s hs using h
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine {
    toFun := fun a => (⟨a.val * (s (f a.val))⁻¹, ?_⟩, ⟨f a.val, a.property⟩)
    invFun := fun b => ⟨b.1.val * s b.2.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
  · change g (f (b.1.val * s b.2.val)) = 1
    rw [map_mul, hs, (show f b.1.val = 1 from b.1.property), one_mul]
    exact b.2.property
  · intro a
    exact Subtype.ext (inv_mul_cancel_right _ _)
  · rintro ⟨a,b⟩
    have ht : f (a.val * s b.val) = b.val := by
      rw [map_mul, hs, (show f a.val = 1 from a.property), one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change a.val * s b.val * (s (f (a.val * s b.val)))⁻¹ = a.val
      rw [ht, mul_inv_cancel_right]
    · exact Subtype.ext ht

theorem product (D : CentralizerSquare) :
    D.i * D.e * D.c⁻¹ = (Nat.card D.project.ker : ℂ)⁻¹ * D.lowerWeight := by
  have h := congrArg (fun f : D.top →* D.bottom => Nat.card f.ker) D.square
  rw [ker_comp_card _ _ D.ontoDatum, ker_comp_card _ _ D.ontoDescend,
    ker_comp_card _ _ D.ontoProject] at h
  have h' := congrArg (fun n : ℕ => (n : ℂ)⁻¹) h
  simpa only [i, e, c, lowerWeight, Nat.cast_mul, mul_inv, mul_assoc] using h'

end CentralizerSquare

theorem centralizerIndex : CentralizerIndexStatement.{u,v,w,z} := by
  refine ⟨CentralizerSquare.product, ?_⟩
  intro S _ B _ p hp D b hf hb
  have hx (j : B) : ∑ s ∈ Finset.univ.filter (fun s => p s = j),
      (D s).i * (D s).e * (D s).c⁻¹ = b j := by
    let U := Finset.univ.filter (fun s => p s = j)
    have hu : U.card ≠ 0 := by
      obtain ⟨s, hs⟩ := hp j
      exact (Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩).ne'
    calc
      _ = ∑ _s ∈ U, (U.card : ℂ)⁻¹ * b j := by
        apply Finset.sum_congr rfl
        intro s hs
        have hk := Nat.card_congr (hf s).some
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, (Finset.mem_filter.mp hs).2] at hk
        rw [(D s).product, hb, (Finset.mem_filter.mp hs).2, ← hk]
      _ = b j := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hu),
          one_mul]
  refine ⟨hx, ?_⟩
  intro V _ _ σ
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun s _ => Finset.mem_univ (p s))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hx, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_filter.mp hs).2]

end Langlands.Stabilization.Local.Weighted.Expansions
