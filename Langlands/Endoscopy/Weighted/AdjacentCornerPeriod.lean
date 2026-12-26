import Langlands.Endoscopy.Weighted.AdjacentCorner
import Langlands.Endoscopy.Weighted.AdjacentReflectionTest

/-! # The logarithmic period of a corner lift -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.Adjacent
open Principal TorusLogarithm

variable {G I A B Q F U V P K : Type*} [Group G] [CommGroup A] [CommGroup B] [CommGroup Q]
  [CommGroup F] [CommGroup U] [CommGroup V] [CommGroup P] [CommGroup K]
  {L : TorusComplex G A B} {s : RootSigns G I} {b : G →* MulAut F}
  {t : s.Coordinates b L} {i : I} {h : G} {J : Adjacent A Q} {R : Adjacent U P}

/-- The reflection on a tuple of negative adjacent blocks, including
the signed cochain correction. -/
structure CornerAction (J : Adjacent A Q) (t : s.Coordinates b L) (h : G) (i : I)
    (d : F →* Q) : Prop where
  single : ∀ j, s.neg h j = true ↔ j = i
  back : s.back h i = i
  scalar : ∀ u, b h u = u
  reflect₁ : ∀ x, L.act₀ h (J.a x) = (J.b x)⁻¹
  reflect₂ : ∀ x, L.act₀ h (J.b x) = (J.a x)⁻¹
  diagonal : ∀ u, t.coroot i u = J.highest (d u)

variable [Fintype I] {d : F →* Q}

/-- The cochain correction cancels the second-coroot contribution to
the norm, leaving an inverse first coroot and the auxiliary period. -/
theorem CornerAction.norm (D : J.CornerAction t h i d) {l : A × (I → F)} {w : F}
    (hl : J.CornerValue i d w l) :
    l * t.common.full.act₀ h l = ((J.a (d (w ^ 2)))⁻¹, entry i (w ^ 2)) := by
  classical
  obtain ⟨⟨x,hx⟩,he⟩ := hl
  have ha : s.act b h l.2 = entry i w := by
    funext j
    have hj : s.back h j = i ↔ j = i := by
      rw [← (s.back h).injective.eq_iff (a := j) (b := i),D.back]
    simp [RootSigns.act_apply,D.scalar,he,entry,hj]
  refine Prod.ext ?_ ?_
  · change l.1 * (L.act₀ h l.1 * (t.inversion h (s.act b h l.2))⁻¹) = (J.a (d (w ^ 2)))⁻¹
    have hw : entry i w i = w := by simp [entry]
    rw [ha,t.inversion_at h i D.single,hw,D.diagonal,hx]
    simp only [highest,MonoidHom.mul_apply,map_mul,D.reflect₁,D.reflect₂,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv]
    abel
  · change l.2 * s.act b h l.2 = entry i (w ^ 2)
    rw [ha,he]
    funext j
    by_cases hj : j = i <;> simp [hj,entry,sq]

variable {C : TorusComplex G U V} {a : G →* MulAut K} {r : s.Coordinates a C}
  {p : t.common.full.Map r.common.full} {δ : K →* P}

/-- Exponentiation data for the negative cochain torus. -/
structure CornerExp (J : Adjacent A Q) (R : Adjacent U P) (p : t.common.full.Map r.common.full)
    (d : F →* Q) (δ : K →* P) where
  e : A →* U
  q : (I → F) →* (I → K)
  f : Q →* P
  w : F →* K
  pair : J.Map R e f
  aux : ∀ u j, q u j = w (u j)
  prod : p.f₀ = e.prodMap q
  diag : ∀ u, f (d u) = δ (w u)
  roots : Function.Surjective f
  scalars : Function.Surjective w

namespace CornerExp
variable (E : CornerExp J R p d δ)

include E in
theorem aux_entry (i : I) (v : F) : E.q (entry i v) = entry i (E.w v) := by
  classical
  funext j
  by_cases hj : j = i <;> simp [E.aux,entry,hj]

include E in
theorem lift {k : K} {u : U × (I → K)} (hu : R.CornerValue i δ k u) :
    ∃ v l, E.w v = k ∧ J.CornerValue i d v l ∧ p.f₀ l = u := by
  obtain ⟨⟨x,hx⟩,he⟩ := hu
  obtain ⟨v,hv⟩ := E.scalars k
  obtain ⟨y,hy⟩ := E.roots x
  refine ⟨v,(J.highest y * J.b (d v), entry i v),hv,⟨⟨y,rfl⟩,rfl⟩,?_⟩
  rw [E.prod]
  refine Prod.ext ?_ ?_
  · change E.e (J.highest y * J.b (d v)) = u.1
    simp only [highest,MonoidHom.mul_apply,map_mul,E.pair.coroot₁,E.pair.coroot₂,
      E.diag,hv,hy,hx]
  · change E.q (entry i v) = u.2
    rw [E.aux_entry,hv,he]

/-- The separate first-coroot and auxiliary periods. -/
def first (x : E.w.ker) : p.f₀.ker :=
  ⟨(J.a (d x.val),1),by
    rw [MonoidHom.mem_ker,E.prod]
    change (E.e (J.a (d x.val)),E.q 1) = (1,1)
    rw [E.pair.coroot₁,E.diag,show E.w x.val = 1 from x.property,map_one,map_one,map_one]⟩

def auxiliary (i : I) (x : E.w.ker) : p.f₀.ker :=
  ⟨(1,entry i x.val),by
    rw [MonoidHom.mem_ker,E.prod]
    change (E.e 1,E.q (entry i x.val)) = (1,1)
    rw [map_one,E.aux_entry,show E.w x.val = 1 from x.property]
    have he : entry i (1 : K) = 1 := by classical funext j; simp [entry]
    rw [he]⟩

theorem period (D : J.CornerAction t h i d) {k : K} (hk : k ^ 2 = 1)
    {u : U × (I → K)} (hu : R.CornerValue i δ k u) :
    ∃ l, p.f₀ l = u ∧ ∃ x : E.w.ker,
      ((E.first x)⁻¹ * E.auxiliary i x).val = l * t.common.full.act₀ h l := by
  obtain ⟨v,l,hv,hl,he⟩ := E.lift hu
  refine ⟨l,he,⟨v ^ 2,by rw [MonoidHom.mem_ker,map_pow,hv,hk]⟩,?_⟩
  rw [D.norm hl]
  change (J.a (d (v ^ 2)), (1 : I → F))⁻¹ * (1,entry i (v ^ 2)) = _
  simp

end CornerExp

variable {T W D H M : Type*} [CommGroup T] [CommGroup W] [CommGroup D] [CommGroup H]
  [CommGroup M] [MulDistribMulAction G M] {X : TorusComplex G T W}
  {c : G →* MulAut H} {m : s.Coordinates c X}
  {R₀ : Adjacent T D} {S₀ : Adjacent W D}
  {x : (G → T × (I → H)) × (W × (I → H))} {z : (G → U × (I → K)) × (V × (I → K))}

/-- The positive geometric test from evaluation on the first simple
root and on one auxiliary coordinate. -/
theorem Supported.cornerPeriod (hx : Supported R₀ S₀ i m.common.full h x)
    (D₀ : SliceAction R₀ S₀ m h i) (E : TorusLogCup m.common.full p M)
    (hT : ∀ u : T, ∃ v, v ^ 2 = u) (hW : ∀ u : W, ∃ v, v ^ 2 = u)
    (hH : ∀ u : H, ∃ v, v ^ 2 = u)
    (D₁ : J.CornerAction t h i d) (e : CornerExp J R p d δ)
    {k : K} (hk : k ^ 2 = 1) (hz : R.CornerValue i δ k (z.1 h))
    (α : e.w.ker → D →* M) (aux : e.w.ker → H →* M)
    (hα : ∀ u v, E.right (e.first u) v = α u (S₀.α v.1))
    (haux : ∀ u v, E.right (e.auxiliary i u) v = aux u (v.2 i)) :
    DescentTest E h x z := by
  obtain ⟨l,hl,u,hu⟩ := e.period D₁ hk hz
  refine hx.period D₀ E hT hW hH l hl _ hu ?_
  intro v hv
  have he : S₀.α v.1 = 1 := hv.1.1
  have hi : v.2 i = 1 := hv.2
  rw [map_mul,map_inv,MonoidHom.mul_apply,MonoidHom.inv_apply,hα,haux,he,hi,
    map_one,map_one,inv_one,one_mul]


/-- The three evaluations used on the negative geometric side. Only
logarithmic periods are evaluated, so no extension to a bilinear pairing
on all logarithms is needed. -/
structure CornerEvaluation (R₀ : Adjacent T D) (N : Adjacent B Q) (i : I)
    (E : TorusLogCup m.common.full p M) where
  α : Q → D →* M
  β : Q → D →* M
  aux : F → H →* M
  α_one : α 1 = 1
  β_one : β 1 = 1
  aux_one : aux 1 = 1
  first : ∀ v u, E.left v (R₀.a u,1) = α (N.α v.val.1) u
  second : ∀ v u, E.left v (R₀.b u,1) = β (N.β v.val.1) u
  auxiliary : ∀ v u, E.left v (1,entry i u) = aux (v.val.2 i) u

variable {N : Adjacent B Q} {S : Adjacent V P} {E : TorusLogCup m.common.full p M}

theorem CornerEvaluation.kills (D₀ : CornerEvaluation R₀ N i E)
    {δ₀ : H →* D} {k : H} {u : T × (I → H)} (hu : R₀.CornerValue i δ₀ k u)
    (v : p.f₁.ker) (hv : v.val ∈ N.slice (MulEquiv.refl (I → F)) i) : E.left v u = 1 := by
  obtain ⟨⟨y,hy⟩,he⟩ := hu
  have hα : N.α v.val.1 = 1 := hv.1.1
  have hβ : N.β v.val.1 = 1 := hv.1.2
  have hi : v.val.2 i = 1 := hv.2
  have h : u = (R₀.a y,1) * (R₀.b y,1) * (R₀.b (δ₀ k),1) * (1,entry i k) := by
    exact Prod.ext (by simp [hy,highest]) (by simp [he])
  rw [h,map_mul,map_mul,map_mul,D₀.first,D₀.second,D₀.second,D₀.auxiliary,hα,hβ,hi,
    D₀.α_one,D₀.β_one,D₀.aux_one]
  simp

/-- The positive dual test using evaluation of the geometric corner
value against periods in the logarithmic point slice. -/
theorem Supported.cornerCube (hz : Supported R S i r.common.full h z)
    (D₁ : SliceAction R S r h i) (D₂ : SliceAction J N t h i)
    (hr : r.common.full.regular (z ^ 3).1)
    (e₀ : A →* U) (e₁ : B →* V) (q : (I → F) →* (I → K)) (w : F →* K) (f : Q →* P)
    (h₀ : J.Map R e₀ f) (h₁ : N.Map S e₁ f)
    (he₀ : Function.Surjective e₀) (he₁ : Function.Surjective e₁)
    (hw : Function.Surjective w) (hq : ∀ u j, q u j = w (u j))
    (hp₀ : p.f₀ = e₀.prodMap q) (hp₁ : p.f₁ = e₁.prodMap q)
    (D₀ : CornerEvaluation R₀ N i E) {δ₀ : H →* D} {k : H}
    (hx : R₀.CornerValue i δ₀ k (x.1 h)) : DescentTest E h x z :=
  hz.cube D₁ D₂ E hr e₀ e₁ q w f h₀ h₁ he₀ he₁ hw hq hp₀ hp₁ (D₀.kills hx)

end Langlands.Endoscopy.Weighted.WeylCup.Adjacent
