import Langlands.Endoscopy.Weighted.SignedReflectionPoint

/-! # Simultaneous rank-one adjustment at an orbit of absolute roots -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal

variable {G U V P : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup P]
  {C : TorusComplex G U V} {h : G}

/-- Coordinates of the commuting rank-one factors above a reflection.
The root evaluations split on the point torus. On the product of
coroots the differential is detected by the square of `1 - θ`. -/
structure ReflectionBlock (C : TorusComplex G U V) (h : G) (P : Type*) [CommGroup P] where
  θ : MulAut P
  coroot : P →* U
  root : V →* P
  split : P →* V
  right : ∀ t, root (split t) = t
  diff : ∀ t, root (C.d (coroot t)) = (t / θ t) ^ 2
  inverted : ∀ t, C.act₀ h (coroot t) = (coroot t)⁻¹
  fixed : ∀ v, root v = 1 → C.act₁ h v = v

namespace ReflectionBlock
variable (B : ReflectionBlock C h P)

/-- The ratio is a coroot product and its parameters account for the
change of the chosen pinning around the orbit. -/
def Matches (v : V) (y : U) : Prop := ∃ t, B.coroot t = y ∧ B.root v = B.θ t / t

theorem norm_kernel (hs : ∀ z : V, ∃ w, w ^ 2 = z) {v : V} (hv : B.root v = 1) :
    ∃ w, v = w * C.act₁ h w := by
  obtain ⟨w,rfl⟩ := hs v
  let a := w / B.split (B.root w)
  have ha : B.root a = 1 := by rw [show a = w / _ from rfl,map_div,B.right,div_self']
  refine ⟨a,?_⟩
  rw [B.fixed _ ha,← sq]
  unfold a
  rw [div_pow,← map_pow,← map_pow,hv,map_one,div_one]

/-- One shift removes the entire value at the reflection and puts the
point in the kernel of every rank-one root in the block. -/
theorem adjust (hs : ∀ z : P, ∃ w, w ^ 2 = z) {v : V} {y : U} (hy : B.Matches v y) :
    ∃ u, y * (u⁻¹ * C.act₀ h u) = 1 ∧ B.root (v * C.d u) = 1 := by
  obtain ⟨t,rfl,he⟩ := hy
  obtain ⟨a,rfl⟩ := hs t
  refine ⟨B.coroot a,?_,?_⟩
  · rw [B.inverted,← mul_inv,map_pow,pow_two,mul_inv_cancel]
  · rw [map_mul,he,B.diff,map_pow,div_pow,div_mul_div_cancel,div_self']

theorem matches_mul {v : V} {y : U} (hy : B.Matches v y) (a : P) (ha : B.θ a = a) :
    B.Matches v (B.coroot a * y) := by
  obtain ⟨t,rfl,he⟩ := hy
  exact ⟨a * t,map_mul _ _ _,by rw [map_mul,ha,mul_div_mul_left_eq_div,he]⟩

variable {I K : Type*} [CommGroup K] [Fintype I] {δ : G →* MulAut K}
  {s : RootSigns G I} (r : s.Coordinates δ C) (i : I)

/-- The signed coroot comes from parameters constant under the twist. -/
def Diagonal : Prop := ∀ t, ∃ a, B.θ a = a ∧ B.coroot a = r.coroot i t

theorem adjusted_norm (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i)
    (ha : ∀ t, δ h t = t) (hs : ∀ z : P, ∃ w, w ^ 2 = z)
    (hv : ∀ z : V, ∃ w, w ^ 2 = z) (hk : ∀ z : K, ∃ w, w ^ 2 = z)
    (hd : B.Diagonal r i) (v : V) (f : I → K → K) (y : G → U) (hy : B.Matches v (y h)) :
    ∃ u, Nonempty (PointNorm r.common.full h
      (r.correctedFill v f y * r.common.full.boundary u)) := by
  obtain ⟨a,ha',he⟩ := hd (f i (r.root i v))
  obtain ⟨u,hu,hr⟩ := B.adjust hs (B.matches_mul hy a ha')
  obtain ⟨t,ht⟩ := B.norm_kernel hv hr
  have hz : r.root i v = 1 := by
    have h₀ := congrArg (r.root i) ht
    rw [map_mul,r.kills,mul_one,map_mul,r.reflected_value h i hn hb ha,mul_inv_cancel] at h₀
    exact h₀
  obtain ⟨w,hw⟩ := r.norm_point h i hn hb ha hk t
  refine ⟨(u,1),⟨w,?_,?_⟩⟩
  · change (v, (1 : I → K)) * (C.d u,(1 : I → K)) = _
    rw [← hw,← ht]
    exact Prod.ext rfl (mul_one _)
  · apply Prod.ext
    · change r.inversion h (fun j => f j (r.root j v)) * y h *
        (u⁻¹ * (C.act₀ h u * r.left h 1)) = 1
      rw [map_one,mul_one,r.inversion_at h i hn,← he]
      exact hu
    · change r.right h v * ((1 : I → K)⁻¹ * s.act δ h 1) = 1
      rw [inv_one,map_one,mul_one,mul_one]
      funext j
      simp only [RootSigns.Coordinates.right,MonoidHom.coe_mk,OneHom.coe_mk,Pi.one_apply]
      split
      · rename_i hj
        rw [(hn j).mp hj,r.reflected_value h i hn hb ha,hz,inv_one,inv_one]
      · rfl

end ReflectionBlock

namespace SignedAction.Words
variable {Λ Γ : Type} {I K J : Type*} [Group Λ] [Group Γ] [Fintype I] [CommGroup K]
  [Group J] [MulDistribMulAction Λ J] {Z : TorusComplex Λ U V} {a : Λ →* MulAut K}
  {s : RootSigns Λ I} {L : SignedAction Γ s} {r : s.Coordinates a Z} {j : U →* J}
  {n m : Λ → J} {g : J} {v : V} {A D : I → K} (w : L.Words r j n m g v A D)

/-- The second chamber word differs from the first by rank-one
parameters transported around the orbit with weights from the point. -/
theorem blockPoint (b : I → Bool) (p : s.Restriction n) (q : s.Restriction m)
    (hp : p.Labels j (fun i => r.coroot i (A i)))
    (hq : q.Labels ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => r.coroot i (D i)))
    {l : p.H} {k : q.H} (hl : p.Chamber b l) (hk : q.Chamber b k)
    (f : I → K → K) (he : ∀ g i z, a g (f (s.back g i) z) = f i (a g z))
    (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / D i) = r.root i v)
    (hr : Z.regular (w.corrected f))
    (hr' : ∀ u, r.common.full.regular ((w.input f he hf hr).fill * r.common.full.boundary u).1)
    (h : Λ) (i : I) (hn : ∀ t, (s.reorient b).neg h t = true ↔ t = i)
    (hb : s.back h i = i) (ha : ∀ t, a h t = t) (B : ReflectionBlock Z h P)
    (hs : ∀ z : P, ∃ w, w ^ 2 = z) (hv : ∀ z : V, ∃ w, w ^ 2 = z)
    (hsq : ∀ z : K, ∃ w, w ^ 2 = z) (hd : B.Diagonal r i)
    (t : P) (ht : B.root v * B.θ t = t)
    (hm : g * q.inChamber k h * (h • g)⁻¹ = j (B.coroot t) * p.inChamber l h) :
    ShiftedPointNorm r.common.full h (w.input f he hf hr).fill := by
  have hy : B.Matches v (r.wordChange b (A / D) h * w.y h) := by
    refine ⟨t⁻¹,w.inj ?_,?_⟩
    · rw [w.ratio_change b p q hp hq hl hk,map_inv,map_inv,normalizerRatio]
      calc
        _ = p.inChamber l h * (j (B.coroot t) * p.inChamber l h)⁻¹ := by group
        _ = _ := by rw [← hm]; group
    · rw [map_inv,inv_div_inv]
      exact (mul_div_cancel_right (B.root v) (B.θ t)).symm.trans (congrArg (· / B.θ t) ht)
  have hd' : B.Diagonal (r.reorient b) i := by
    intro z
    dsimp only [RootSigns.Coordinates.reorient]
    split
    · simpa only [map_inv,MonoidHom.inv_apply] using hd z⁻¹
    · exact hd z
  obtain ⟨u,⟨P₀⟩⟩ := B.adjusted_norm (r.reorient b) i hn hb ha hs hv hsq hd' v f
    (fun g => r.wordChange b (A / D) g * w.y g) hy
  apply (r.changeCoords b).shiftedPoint (w.input f he hf hr).cycle hr' (r.changeShift b v f) u
  dsimp only [RootSigns.Coordinates.changeCoords]
  rw [w.change_fill b f he hf hr]
  exact P₀

end SignedAction.Words
end Langlands.Endoscopy.Weighted.WeylCup
