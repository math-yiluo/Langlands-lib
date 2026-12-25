import Langlands.Endoscopy.Generic.SignedSplitting
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Endoscopy.Generic.SignedShiftProof

/-! # Simultaneous splitting for the two commuting operators -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Matrix
namespace SignedSplitting

variable {F : Type} [Field F] [CharZero F] {A : Type} [AddCommGroup A] [Module F A]
    (S P : Module.End F A)

private theorem decompose (hS : Function.Involutive S) (hP : ∀ a, P (P a) = P a)
    (hc : ∀ a, S (P a) = P (S a)) :
    let X := LinearMap.ker (S - LinearMap.id) ⊓ LinearMap.ker (P - LinearMap.id)
    let Y := LinearMap.ker (S - LinearMap.id) ⊓ LinearMap.ker P
    let T := LinearMap.ker (S + LinearMap.id)
    ∃ (i : ((X × Y) × T) ≃ₗ[F] A) (q : Module.End F T),
      (∀ y, i y = y.1.1.val + y.1.2.val + y.2.val) ∧
      (∀ y, S (i y) = -i (-y.1,y.2)) ∧
      ∀ y, i ((y.1.1,0),q y.2) = P (i y) := by
  intro X Y T
  have hX (x : X) : S x.val = x.val ∧ P x.val = x.val := by
    simpa only [X, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero] using x.property
  have hY (y : Y) : S y.val = y.val ∧ P y.val = 0 := by
    simpa only [Y, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero] using y.property
  have hT (t : T) : S t.val = -t.val := eq_neg_of_add_eq_zero_left t.property
  let f := (X.subtype.coprod Y.subtype).coprod T.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨x,y⟩,t⟩ h
    change x.val + y.val + t.val = 0 at h
    have h' := congrArg S h
    rw [map_add, map_add, (hX x).1, (hY y).1, hT, map_zero] at h'
    have ht : t.val = 0 := by
      have hh : (2 : F) • t.val = 0 := by
        rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp (add_left_cancel (h'.trans h.symm))
      exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
    rw [ht, add_zero] at h
    have hx := congrArg P h
    rw [map_add, (hX x).2, (hY y).2, add_zero, map_zero] at hx
    rw [hx, zero_add] at h
    exact Prod.ext (Prod.ext (Subtype.ext hx) (Subtype.ext h)) (Subtype.ext ht)
  have hsurj : Function.Surjective f := by
    intro a
    let m := (2 : F)⁻¹ • (a + S a)
    let t := (2 : F)⁻¹ • (a - S a)
    have hm : S m = m := by simp only [m, map_smul, map_add, hS a, add_comm (S a) a]
    have ht : t ∈ T := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
      unfold t
      rw [map_smul, map_sub, hS a, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
    have hx : P m ∈ X := by
      simp only [X, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        hc, hm, hP, sub_self, and_self]
    have hy : m - P m ∈ Y := by
      simp only [Y, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        map_sub, hc, hm, hP, sub_self, and_self]
    refine ⟨((⟨_,hx⟩,⟨_,hy⟩),⟨_,ht⟩), ?_⟩
    change P m + (m - P m) + t = a
    rw [add_sub_cancel, show m + t = a by
      unfold m t
      rw [← smul_add, add_add_sub_cancel, ← two_smul F, inv_smul_smul₀ two_ne_zero]]
  let q : Module.End F T := P.restrict (by
    intro t ht
    change S t + t = 0 at ht
    change S (P t) + P t = 0
    rw [hc, ← map_add, ht, map_zero])
  refine ⟨LinearEquiv.ofBijective f ⟨hinj,hsurj⟩, q, fun _ => rfl, ?_, ?_⟩
  · rintro ⟨⟨x,y⟩,t⟩
    change S (x.val + y.val + t.val) = -(-x.val + -y.val + t.val)
    rw [map_add, map_add, (hX x).1, (hY y).1, hT]
    abel
  · rintro ⟨⟨x,y⟩,t⟩
    change x.val + 0 + P t.val = P (x.val + y.val + t.val)
    rw [map_add, map_add, (hX x).2, (hY y).2]

end SignedSplitting

open SignedSplitting in
theorem signedSplitting : SignedSplittingStatement := by
  intro F E _ _ _ _ _ σ hσ n X Y T S P
  obtain ⟨_,_,hS,htr,_⟩ := signedTrace σ hσ (n+1)
  obtain ⟨hz,_,_,hP,hc,_⟩ := signedShift σ n
  constructor
  · let tr := Matrix.transposeLinearEquiv (Fin (n+1)) (Fin (n+1)) F E
    have hm : ∀ x ∈ X, tr x ∈ Y := by
      intro x hx
      have hs : S x = x := sub_eq_zero.mp hx.1
      have hp : P x = x := sub_eq_zero.mp hx.2
      change S xᵀ - xᵀ = 0 ∧ P xᵀ = 0
      constructor
      · rw [show S xᵀ = (S x)ᵀ from htr x, hs, sub_self]
      · ext i j
        change (if i < j then x j i else 0) = 0
        split
        · rename_i hij
          change strictUpperProjection F E _ x = x at hp
          have hh := congrArg (fun a : Matrix (Fin (n+1)) (Fin (n+1)) E => a j i) hp.symm
          simpa [strictUpperProjection, not_lt_of_ge hij.le] using hh
        · rfl
    let g : X →ₗ[F] Y := tr.toLinearMap.restrict hm
    apply LinearMap.finrank_le_finrank_of_injective (f := g)
    intro x y h
    exact Subtype.ext (tr.injective (congrArg Subtype.val h))
  · obtain ⟨i,q,hi,hs,hq⟩ := decompose S P hS hP hc
    have ht : oppositeUnitShift (n+1) E ∈ T := by
      change signedAdjoint σ (n+1) _ + _ = 0
      rw [hz, LinearMap.id_apply, neg_add_cancel]
    refine ⟨i,q,⟨_,ht⟩,hi,hs,hq,?_⟩
    exact (hi (0,⟨_,ht⟩)).trans (by simp)

end Langlands.Endoscopy.Generic
