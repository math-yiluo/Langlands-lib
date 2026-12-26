import Langlands.Endoscopy.Weighted.SignedReflectionPoint

/-! # Exponentiation in the signed complex -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns
open Principal

variable {G I A B F U V K : Type*} [Group G] [CommGroup A] [CommGroup B] [CommGroup F]
  [CommGroup U] [CommGroup V] [CommGroup K]
  {L : TorusComplex G A B} {Y : TorusComplex G U V} {s : RootSigns G I}
  {b : G →* MulAut F} {a : G →* MulAut K}
  {t : s.Coordinates b L} {r : s.Coordinates a Y} {p : L.Map Y} {w : F →* K}

/-- Compatibility of the original exponential and the scalar exponential
with the signed coordinates on the logarithmic and dual tori. -/
structure Exponential (t : s.Coordinates b L) (r : s.Coordinates a Y)
    (p : L.Map Y) (w : F →* K) : Prop where
  equiv : ∀ g u, w (b g u) = a g (w u)
  coroot : ∀ i u, p.f₀ (t.coroot i u) = r.coroot i (w u)
  root : ∀ i v, w (t.root i v) = r.root i (p.f₁ v)

namespace Exponential
variable (e : Exponential t r p w)

def aux (I : Type*) (w : F →* K) : (I → F) →* (I → K) where
  toFun x i := w (x i)
  map_one' := by funext i; exact map_one w
  map_mul' x y := by funext i; exact map_mul w _ _

theorem aux_surjective (I : Type*) (hw : Function.Surjective w) : Function.Surjective (aux I w) := by
  intro x
  choose y hy using fun i => hw (x i)
  exact ⟨y,funext hy⟩

include e in
theorem act (g : G) (x : I → F) : aux I w (s.act b g x) = s.act a g (aux I w x) :=
  funext fun _ => e.equiv _ _

include e in
theorem right (g : G) (v : B) : aux I w (t.right g v) = r.right g (p.f₁ v) := by
  funext i
  change w (if s.neg g i then (t.root i (L.act₁ g v))⁻¹ else 1) =
    if s.neg g i then (r.root i (Y.act₁ g (p.f₁ v)))⁻¹ else 1
  split <;> simp [e.root,p.eq₁]

theorem reorient (c : I → Bool) (e : Exponential t r p w) :
    Exponential (t.reorient c) (r.reorient c) p w where
  equiv := e.equiv
  coroot i u := by simp only [Coordinates.reorient]; split <;> simp [e.coroot]
  root i v := by simp only [Coordinates.reorient]; split <;> simp [e.root]

variable [Fintype I]

include e in
theorem product (c : I → Bool) (x : I → F) :
    p.f₀ (t.changeProduct c x) = r.changeProduct c (aux I w x) := by
  simp only [Coordinates.changeProduct,MonoidHom.coe_mk,OneHom.coe_mk,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split <;> simp [e.coroot,aux]

include e in
theorem left (g : G) (x : I → F) : p.f₀ (t.left g x) = r.left g (aux I w x) := by
  change p.f₀ ((t.changeProduct (s.neg g) (s.act b g x))⁻¹) =
    (r.changeProduct (s.neg g) (s.act a g (aux I w x)))⁻¹
  rw [map_inv,e.product,e.act]

/-- Exponentiate both original and auxiliary coordinates. -/
def full : t.common.full.Map r.common.full where
  f₀ := p.f₀.prodMap (aux I w)
  f₁ := p.f₁.prodMap (aux I w)
  eq₀ g u := by
    refine Prod.ext ?_ (e.act g u.2)
    change p.f₀ (L.act₀ g u.1 * t.left g u.2) = Y.act₀ g (p.f₀ u.1) * r.left g (aux I w u.2)
    rw [map_mul,p.eq₀,e.left]
  eq₁ g v := by
    refine Prod.ext (p.eq₁ g v.1) ?_
    change aux I w (s.act b g v.2 * t.right g v.1) =
      s.act a g (aux I w v.2) * r.right g (p.f₁ v.1)
    rw [map_mul,e.act,e.right]
  comm u := Prod.ext (p.comm u.1) rfl
  regular y hy := ⟨p.regular (fun g => (y g).1) hy.1,trivial⟩

theorem surj₀ (hp : Function.Surjective p.f₀) (hw : Function.Surjective w) :
    Function.Surjective e.full.f₀ := by
  rintro ⟨u,x⟩
  obtain ⟨v,rfl⟩ := hp u
  obtain ⟨y,rfl⟩ := aux_surjective I hw x
  exact ⟨(v,y),rfl⟩

theorem surj₁ (hp : Function.Surjective p.f₁) (hw : Function.Surjective w) :
    Function.Surjective e.full.f₁ := by
  rintro ⟨u,x⟩
  obtain ⟨v,rfl⟩ := hp u
  obtain ⟨y,rfl⟩ := aux_surjective I hw x
  exact ⟨(v,y),rfl⟩

theorem change₀ (c : I → Bool) (u : A × (I → F)) :
    (e.reorient c).full.f₀ ((t.changeCoords c).f.f₀ u) = (r.changeCoords c).f.f₀ (e.full.f₀ u) := by
  refine Prod.ext ?_ rfl
  change p.f₀ (u.1 * t.changeProduct c u.2) = p.f₀ u.1 * r.changeProduct c (aux I w u.2)
  rw [map_mul,e.product]

theorem change₁ (c : I → Bool) (v : B × (I → F)) :
    (e.reorient c).full.f₁ ((t.changeCoords c).f.f₁ v) = (r.changeCoords c).f.f₁ (e.full.f₁ v) := by
  refine Prod.ext rfl ?_
  change aux I w (v.2 * t.changeValues c v.1) = aux I w v.2 * r.changeValues c (p.f₁ v.1)
  rw [map_mul]
  congr 1
  funext i
  change w (if c i then t.root i v.1 else 1) = if c i then r.root i (p.f₁ v.1) else 1
  split <;> simp [e.root]

end Exponential
end Langlands.Endoscopy.Weighted.RootSigns
