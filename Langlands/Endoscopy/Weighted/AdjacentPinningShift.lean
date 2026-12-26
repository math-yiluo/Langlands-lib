import Langlands.Endoscopy.Weighted.AdjacentInversions
import Langlands.Endoscopy.Weighted.ReflectionPinning

/-! # Equalizing the two pinning coefficients of adjacent pairs -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.Adjacent
open Principal

variable {G I K U V P : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  [CommGroup P] {C : TorusComplex G U V} {h : G} (R : Adjacent U P) (S : Adjacent V P)

def roots : U →* (P × P) := R.α.prod R.β

def highest : P →* U := R.a * R.b

/-- Solve for the two coroot parameters by the determinant-three Cartan
matrix, retaining their product. -/
theorem solve (hc : ∀ t : P, ∃ x, x ^ 3 = t) (z : P × P) :
    ∃ x y, R.roots (R.a x * R.b y) = z ∧ x * y = z.1 * z.2 := by
  obtain ⟨x,hx⟩ := hc (z.1 ^ 2 * z.2)
  refine ⟨x,z.1 * z.2 / x,Prod.ext ?_ ?_,by rw [mul_div_cancel]⟩
  · change R.α (R.a x * R.b _) = _
    rw [map_mul,R.aa,R.ab,inv_div,← mul_div_assoc,← pow_succ,hx,sq,mul_assoc,mul_div_cancel_right]
  · change R.β (R.a x * R.b _) = _
    rw [map_mul,R.ba,R.bb,div_pow,mul_pow,← div_eq_inv_mul]
    have he : x ^ 2 * x = z.1 ^ 2 * z.2 := by rw [← pow_succ,hx]
    rw [div_div,he,sq z.2,← mul_assoc,mul_div_cancel_left]

/-- The twist on simple-root coordinates and the reflection action on
absolute coroots, allowing interchanges inside the pairs. -/
structure Action (C : TorusComplex G U V) (h : G) where
  twist : MulAut (P × P)
  diff : ∀ u, S.roots (C.d u) = R.roots u / twist (R.roots u)
  reflect₁ : ∀ x, C.act₀ h (R.a x) = (R.b x)⁻¹
  reflect₂ : ∀ y, C.act₀ h (R.b y) = (R.a y)⁻¹

variable {R S}
/-- The conditions on the pair after adjustment for an exceptional
reflection test. -/
structure Supported (R : Adjacent U P) (S : Adjacent V P) {I K : Type*} [CommGroup K]
    (i : I) (X : TorusComplex G (U × (I → K)) (V × (I → K))) (h : G)
    (x : (G → U × (I → K)) × (V × (I → K))) : Prop where
  cycle : X.IsCycle x
  one : x.1 h = 1
  point : x.2 ∈ S.slice (MulEquiv.refl _) i
  central : ∀ g, g * h = h * g → x.1 g ∈ R.slice (MulEquiv.refl _) i

namespace Action
variable (A : R.Action S C h)

include A in
theorem change (hc : ∀ t : P, ∃ x, x ^ 3 = t) (z : P × P) :
    ∃ u, R.roots u = z ∧ u⁻¹ * C.act₀ h u = (R.highest (z.1 * z.2))⁻¹ := by
  obtain ⟨x,y,he,hm⟩ := R.solve hc z
  refine ⟨_,he,?_⟩
  rw [map_mul,A.reflect₁,A.reflect₂,← hm,highest,MonoidHom.mul_apply,map_mul,map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv]
  abel

/-- The shifted pinning has constant coefficients, fixed by the twist. -/
theorem point {v : V} {c : P × P} (hv : S.roots v * A.twist c = c)
    {d : P} (hd : A.twist (d,d) = (d,d)) {u : U} (hu : R.roots u = (d,d) / c) :
    v * C.d u ∈ S.kernel := by
  have e : S.roots (v * C.d u) = 1 := by
    rw [map_mul,A.diff,hu,map_div,hd,div_div_div_cancel_left,← mul_div_assoc,hv,div_self']
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

variable [Fintype I] {δ : G →* MulAut K} {s : RootSigns G I} (r : s.Coordinates δ C)
  (i : I) (v : V) (f : I → K → K) (y : G → U)

/-- One and the same shift makes the reflection value trivial, puts the
point in the kernel and equalizes the two root coefficients. -/
theorem shift (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i)
    (ha : ∀ t, δ h t = t) (hc : ∀ t : P, ∃ x, x ^ 3 = t)
    (hker : ∀ x ∈ S.kernel, r.root i x = 1)
    (c : P × P) (hv : S.roots v * A.twist c = c)
    (m z d : P) (hy : y h = R.highest (m / (c.1 * c.2)))
    (hf : r.coroot i (f i 1) = R.highest z)
    (hd : A.twist (d,d) = (d,d)) (hsq : d ^ 2 = z * m) :
    ∃ u, R.roots u = (d,d) / c ∧ v * C.d u ∈ S.kernel ∧
      (r.correctedFill v f y * r.common.full.boundary (u,1)).1 h = 1 := by
  obtain ⟨u,hu,he⟩ := A.change hc ((d,d) / c)
  have hp := A.point hv hd hu
  refine ⟨u,hu,hp,Prod.ext ?_ ?_⟩
  · have hz := hker _ hp
    rw [map_mul,r.kills,mul_one] at hz
    change r.inversion h (fun j => f j (r.root j v)) * y h *
      (u⁻¹ * (C.act₀ h u * r.left h 1)) = 1
    have he' : ((d,d) / c).1 * ((d,d) / c).2 = z * (m / (c.1 * c.2)) := by
      change d / c.1 * (d / c.2) = _
      rw [div_mul_div_comm,← sq,hsq,mul_div_assoc]
    rw [map_one,mul_one,he,he',r.inversion_at h i hn,hz,hf,hy,← map_mul,mul_inv_cancel]
  · have hz := hker _ hp
    rw [map_mul,r.kills,mul_one] at hz
    change (r.right h v * ((1 : I → K)⁻¹ * s.act δ h 1)) = 1
    rw [inv_one,map_one,mul_one,mul_one]
    funext j
    simp only [RootSigns.Coordinates.right,MonoidHom.coe_mk,OneHom.coe_mk,Pi.one_apply]
    split
    · rename_i hj
      rw [(hn j).mp hj,r.reflected_value h i hn hb ha,hz,inv_one,inv_one]
    · rfl

variable {J Z : Type*} [Group J] [MulAction J Z] {j : U →* J}

/-- Apply the equality of pinning vectors on the sign-preserving part
of the centralizer after the two coefficients have been equalized. -/
theorem supported (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i)
    (ha : ∀ t, δ h t = t) (hc : ∀ t : P, ∃ x, x ^ 3 = t) (hs : ∀ t : K, ∃ x, x ^ 2 = t)
    (hker : ∀ x ∈ S.kernel, r.root i x = 1)
    (c : P × P) (hv : S.roots v * A.twist c = c)
    (m z d : P) (hy : y h = R.highest (m / (c.1 * c.2)))
    (hf : r.coroot i (f i 1) = R.highest z)
    (hd : A.twist (d,d) = (d,d)) (hsq : d ^ 2 = z * m)
    (hα : ∀ u, R.α (C.act₀ h u) = (R.β u)⁻¹)
    (hfold : ∀ j t, R.α (r.coroot j t) = R.β (r.coroot j t))
    (he : ∀ j z, f (s.back h j) z = f j z)
    (hx : r.common.full.IsCycle (r.correctedFill v f y))
    (hr : ∀ u, r.common.full.regular (r.correctedFill v f y * r.common.full.boundary (u,1)).1)
    (w : R.PinnedVector j Z)
    (hw : ∀ u, R.roots u * c = (d,d) → ∀ g, g * h = h * g → s.neg g i = false →
      j (y g * (u⁻¹ * C.act₀ g u)) • w.family 1 = w.family 1) :
    ∃ u : U, Supported R S i r.common.full h
      (r.correctedFill v f y * r.common.full.boundary (u,1)) := by
  obtain ⟨u,hu,hp,ho⟩ := A.shift r i v f y hn hb ha hc hker c hv m z d hy hf hd hsq
  have hxu := shiftedCycle hx (u,1) (hr u)
  have hfix (k : I) : r.root k (C.act₁ h v) = r.root k v := by
    have hx₀ := congrArg Prod.fst (hx.2.2 h)
    change C.d ((r.correctedFill v f y).1 h).1 = v⁻¹ * C.act₁ h v at hx₀
    have e := r.kills k ((r.correctedFill v f y).1 h).1
    rw [hx₀,map_mul,map_inv,inv_mul_eq_one] at e
    exact e.symm
  refine ⟨u,hxu,ho,?_,R.corrected_slice r ha hα hfold v f hfix he w hn hb hs y u hxu ho
    (hw u (by rw [hu,div_mul_cancel]))⟩
  rw [mem_slice]
  exact ⟨hp,by change ((1 : I → K) * 1) i = 1; simp⟩

end Action
end Langlands.Endoscopy.Weighted.WeylCup.Adjacent
