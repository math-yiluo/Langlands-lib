import Langlands.Endoscopy.Generic.SignedBrackets
import Langlands.Endoscopy.Generic.SignedShiftProof
import Langlands.Endoscopy.Generic.SignedTraceProof

/-! # Splitting the alternating trace pairing -/

noncomputable section
namespace Langlands.Endoscopy.Generic
namespace SignedBrackets

variable {F : Type} [Field F] {A M T : Type}
    [AddCommGroup M] [AddCommGroup T] [Module F M] [Module F T]

private theorem splitForm [AddCommGroup A] [Module F A] (i : (M × T) ≃ₗ[F] A)
    {B : LinearMap.BilinForm F A} (hs : B.IsSymm) (hn : B.Nondegenerate)
    (ho : ∀ m t, B (i (m,0)) (i (0,t)) = 0) :
    ∃ (γ : LinearMap.BilinForm F M) (β : LinearMap.BilinForm F T),
      γ.IsSymm ∧ γ.Nondegenerate ∧ β.IsSymm ∧ β.Nondegenerate ∧
      (∀ v w, β v w = B (i (0,v)) (i (0,w))) ∧
      ∀ u v, B (i u) (i v) = γ u.1 v.1 + β u.2 v.2 := by
  let l := i.toLinearMap.comp (LinearMap.inl F M T)
  let r := i.toLinearMap.comp (LinearMap.inr F M T)
  let γ := B.comp l l
  let β := B.comp r r
  have splitB (u v : M × T) : B (i u) (i v) = γ u.1 v.1 + β u.2 v.2 := by
    have e (w : M × T) : i w = i (w.1,0) + i (0,w.2) := by rw [← map_add]; simp
    rw [e u, e v, map_add B, LinearMap.add_apply, map_add, map_add, ho,
      hs.eq (i (0,u.2)) (i (v.1,0)), ho, zero_add, add_zero]
    rfl
  have sep (u : M × T) (h : ∀ v : M × T, γ u.1 v.1 + β u.2 v.2 = 0) : u = 0 := by
    apply i.injective
    rw [map_zero]
    apply hn.1
    intro a
    obtain ⟨v,rfl⟩ := i.surjective a
    exact (splitB u v).trans (h v)
  have gsym : γ.IsSymm := ⟨fun v w => hs.eq (l v) (l w)⟩
  have bsym : β.IsSymm := ⟨fun v w => hs.eq (r v) (r w)⟩
  have gsep : γ.SeparatingLeft := fun u h =>
    congrArg Prod.fst (sep (u,0) (by intro v; simp [h]))
  have bsep : β.SeparatingLeft := fun u h =>
    congrArg Prod.snd (sep (0,u) (by intro v; simp [h]))
  exact ⟨γ, β, gsym, ⟨gsep, fun v h => gsep v fun w => (gsym.eq v w).trans (h w)⟩,
    bsym, ⟨bsep, fun v h => bsep v fun w => (bsym.eq v w).trans (h w)⟩, fun _ _ => rfl, splitB⟩

private def commutator [Ring A] [Algebra F A] (i : M ≃ₗ[F] A) : M →ₗ[F] M →ₗ[F] M :=
  LinearMap.mk₂ F (fun v w => i.symm (i v * i w - i w * i v))
    (by intros; simp only [map_add, add_mul, mul_add, map_sub]; abel)
    (by intros; simp [← smul_sub])
    (by intros; simp only [map_add, add_mul, mul_add, map_sub]; abel)
    (by intros; simp [← smul_sub])

private def additive (c : M →ₗ[F] M →ₗ[F] M) : M →+ M →+ M :=
  AddMonoidHom.mk' (fun u => (c u).toAddMonoidHom) (by
    intro v w; ext x; simp)

private theorem grade [CharZero F] [Ring A] [Algebra F A]
    (i : (M × T) ≃ₗ[F] A) (S : Module.End F A)
    (hm : ∀ a b, S (a*b) = S b * S a) (hi : ∀ u, S (i u) = -i (-u.1,u.2)) :
    let b := commutator i
    (∀ v w, (b (0,v) (0,w)).1 = 0) ∧ (∀ v w, (b (0,v) (w,0)).2 = 0) := by
  intro b
  have hb (u v : M × T) : i (b u v) = i u * i v - i v * i u := i.apply_symm_apply _
  have ht (v : T) : S (i (0,v)) = -i (0,v) := by rw [hi]; simp
  have hx (w : M) : S (i (w,0)) = i (w,0) := by
    rw [hi, ← map_neg]; simp
  have h (v : T) (u : M × T) : S (i (b (0,v) u)) =
      i (0,v) * S (i u) - S (i u) * i (0,v) := by
    rw [hb, map_sub, hm, hm, ht, mul_neg, neg_mul, neg_sub_neg]
  constructor
  · intro v w
    have e := h v (0,w)
    rw [hi, ht, mul_neg, neg_mul, neg_sub_neg, ← neg_sub, ← hb] at e
    have hh := congrArg Prod.fst (i.injective (neg_injective e))
    change -(b (0,v) (0,w)).1 = (b (0,v) (0,w)).1 at hh
    exact (smul_eq_zero.mp (show (2 : F) • (b (0,v) (0,w)).1 = 0 by
      rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hh)).resolve_left two_ne_zero
  · intro v w
    have e := h v (w,0)
    rw [hi, hx, ← hb, ← map_neg] at e
    have hh := congrArg Prod.snd (i.injective e)
    change -(b (0,v) (w,0)).2 = (b (0,v) (w,0)).2 at hh
    exact (smul_eq_zero.mp (show (2 : F) • (b (0,v) (w,0)).2 = 0 by
      rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hh)).resolve_left two_ne_zero

end SignedBrackets

set_option maxHeartbeats 1400000 in
open SignedBrackets in
theorem signedBrackets : SignedBracketsStatement := by
  intro F E _ _ _ _ _ σ hσ n X Y T _ _ _ _ _ _ i q z S P Z B hi hp hz
  obtain ⟨_,hm,_,_,_,hs,hn,_,ho,ha⟩ := signedTrace σ hσ (n+1)
  obtain ⟨_,_,_,hP,_,hk,hv,hc⟩ := signedShift σ n
  have orth (v : X × Y) (w : T) : B (i (v,0)) (i (0,w)) = 0 := by
    apply ho
    · change S _ = _
      rw [hi, ← map_neg]; simp
    · change S _ = _
      rw [hi]; simp
  obtain ⟨γ,β,hgs,hgn,hbs,hbn,hβ,hsplit⟩ := splitForm i hs hn orth
  let b := commutator i
  let j := LinearMap.inl F (X × Y) T
  let k := LinearMap.inr F (X × Y) T
  let b' := LinearMap.mk₂ F (fun v w : T => (b (0,v) (0,w)).2)
    (by intro v w t; rw [show ((0,v+w) : (X × Y) × T) = (0,v) + (0,w) by simp,
      map_add, LinearMap.add_apply]; rfl)
    (by intro a v w; rw [show ((0,a • v) : (X × Y) × T) = a • ((0,v) : (X × Y) × T) by simp,
      map_smul, LinearMap.smul_apply]; rfl)
    (by intro v w t; rw [show ((0,w+t) : (X × Y) × T) = (0,w) + (0,t) by simp, map_add]; rfl)
    (by intro a v w; rw [show ((0,a • w) : (X × Y) × T) = a • ((0,w) : (X × Y) × T) by simp,
      map_smul]; rfl)
  let d := (LinearMap.fst F (X × Y) T).comp ((b (0,z)).comp j)
  let d' := b' z
  have hb (v w) : i (b v w) = i v * i w - i w * i v := i.apply_symm_apply _
  obtain ⟨ht,hx⟩ := grade i S hm hi
  have ht' (v w) : b (0,v) (0,w) = (0,b' v w) := Prod.ext (ht v w) rfl
  have hx' (v) : b (0,z) (v,0) = (d v,0) := Prod.ext rfl (hx z v)
  have hdx (v) : i (d v,0) = Z * i (v,0) - i (v,0) * Z := by rw [← hx', hb, hz]
  have hdt (v) : i (0,d' v) = Z * i (0,v) - i (0,v) * Z := by
    unfold d'
    rw [← ht', hb, hz]
  let β₀ := B.comp i.toLinearMap i.toLinearMap
  have he (v w) : β₀ v w = B (i v) (i w) := rfl
  have hf (v w) : β₀ v w = γ v.1 w.1 + β v.2 w.2 := hsplit v w
  have hh (v w) : β₀ (0,z) (b v w) = γ (d v.1) w.1 + β (d' v.2) w.2 := by
    have hid : b (0,z) v = (d v.1,d' v.2) := by
      calc
        _ = b (0,z) (v.1,0) + b (0,z) (0,v.2) := by rw [← map_add]; simp
        _ = _ := by rw [hx', ht']; simp [d']
    have haux : β₀ (0,z) (b v w) = β₀ (b (0,z) v) w := by
      rw [he, he, hb, hb]
      exact (ha _ _ _).symm
    rw [haux, hid, hf]
  have h1 (v w) : β₀ (0,z) (b (v,0) (w,0)) = γ (d v) w := by rw [hh]; simp
  have h2 (v w) : β₀ (0,z) (b (0,v) (0,w)) = β (d' v) w := by rw [hh]; simp
  have hsk (v w) : β₀ (0,z) (b v w) = -β₀ (0,z) (b w v) := by
    have heq : b v w = -b w v := by apply i.injective; rw [map_neg, hb, hb, neg_sub]
    rw [heq, map_neg]
  let p := fun v : (X × Y) × T => ((v.1.1,(0 : Y)),q v.2)
  have hpr (v w) : β₀ (0,z) (b (p v) w) = β₀ (0,z) (b v (w - p w)) := by
    unfold p
    rw [he, he, hz, hb, hb, map_sub i, hp, hp]
    exact congrArg (Algebra.trace F E) (hc (i v) (i w))
  have hpx (v : X × Y) : p (v,0) = ((v.1,0),0) := by simp [p]
  have hpt (v : T) : p (0,v) = (0,q v) := rfl
  have hp' (u) : i (p u) = P (i u) := hp u
  have hkernel (u) (h : Z * i u - i u * Z = 0) : p u = 0 := by
    apply i.injective
    rw [hp', map_zero]
    exact hk _ (sub_eq_zero.mp h)
  refine ⟨β₀, γ, β, additive b, additive b', d, d', he, hβ, hdt, hgs, hgn, hbs, hbn,
    hb, ht', ?_, ?_, hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [hf]; simp
  · intro v w
    change β (d' v) w = β z (b' v w)
    rw [← h2, ht', hf]; simp
  · intro v w
    rw [← h1, ← h1]; exact hsk _ _
  · intro v w
    have h := hpr (v,0) (w,0)
    rw [hpx, hpx, show ((w,0) : (X × Y) × T) - ((w.1,0),0) = ((0,w.2),0) by ext <;> simp,
      h1, h1] at h
    exact h
  · intro v
    have h : p (p (0,v)) = p (0,v) := by
      apply i.injective
      rw [hp', hp']
      exact hP _
    exact congrArg Prod.snd h
  · intro v w
    rw [← h2, ← h2]; exact hsk _ _
  · intro v w
    have h := hpr (0,v) (0,w)
    rw [hpt, hpt, show ((0,w) : (X × Y) × T) - (0,q w) = (0,w-q w) by simp,
      h2, h2] at h
    exact h
  · intro v h
    have ha := hkernel (v,0) (by rw [← hdx, h]; exact map_zero i)
    exact congrArg (fun u => u.1.1) ha
  · intro v h
    have ha := hkernel (0,v) (by rw [← hdt, h]; exact map_zero i)
    exact congrArg Prod.snd ha
  · intro v h
    have hzero : P (i (0,v)) = 0 := by rw [← hp', hpt, h]; exact map_zero i
    rw [hβ, hz]
    change Algebra.trace F E (Matrix.trace (oppositeUnitShift (n+1) E * i (0,v))) = 0
    rw [hv _ hzero, map_zero]

end Langlands.Endoscopy.Generic
