import Langlands.Endoscopy.Weighted.SignedExponential

/-! # Pairing the periods of the signed enlargement -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns.Exponential
open Principal TorusLogarithm

variable {G I A B F U V K T W H M : Type*} [Group G] [CommGroup A] [CommGroup B]
  [CommGroup F] [CommGroup U] [CommGroup V] [CommGroup K] [CommGroup T] [CommGroup W]
  [CommGroup H] [CommGroup M] {w : F →* K}

section Product
variable {m : A →* U}

def base (x : (m.prodMap (aux I w)).ker) : m.ker :=
  ⟨x.val.1, congrArg Prod.fst (MonoidHom.mem_ker.mp x.property)⟩

def extra (x : (m.prodMap (aux I w)).ker) (i : I) : w.ker :=
  ⟨x.val.2 i, congrFun (congrArg Prod.snd (MonoidHom.mem_ker.mp x.property)) i⟩

variable [Fintype I]

/-- The auxiliary periods are paired with the inverse sign. -/
def pair (D : m.ker →* T →* M) (χ : w.ker →* H →* M) :
    (m.prodMap (aux I w)).ker →* T × (I → H) →* M where
  toFun x := {
    toFun := fun y => D (base x) y.1 / ∏ i, χ (extra x i) (y.2 i)
    map_one' := by simp
    map_mul' := by
      intro y z
      simp only [Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,map_mul,Finset.prod_mul_distrib]
      exact mul_div_mul_comm _ _ _ _ }
  map_one' := by
    ext y
    change D 1 y.1 / ∏ i, χ 1 (y.2 i) = (1 : M)
    simp
  map_mul' x y := by
    ext z
    change D (base x * base y) z.1 / (∏ i, χ (extra x i * extra y i) (z.2 i)) =
      D (base x) z.1 / (∏ i, χ (extra x i) (z.2 i)) *
      (D (base y) z.1 / ∏ i, χ (extra y i) (z.2 i))
    simp only [map_mul,MonoidHom.mul_apply,Finset.prod_mul_distrib]
    exact mul_div_mul_comm _ _ _ _

theorem pair_apply (D : m.ker →* T →* M) (χ : w.ker →* H →* M)
    (x : (m.prodMap (aux I w)).ker) (y : T × (I → H)) :
    pair D χ x y = D (base x) y.1 / ∏ i, χ (extra x i) (y.2 i) := rfl

end Product

variable {L : TorusComplex G A B} {Y : TorusComplex G U V} {s : RootSigns G I}
  {b : G →* MulAut F} {a : G →* MulAut K} {t : s.Coordinates b L} {r : s.Coordinates a Y}
  {p : L.Map Y} (e : Exponential t r p w)

/-- Actions, root values and coroots on periods. -/
def scalar (g : G) (x : w.ker) : w.ker :=
  ⟨b g x.val,by rw [MonoidHom.mem_ker,e.equiv,show w x.val = 1 from x.property,map_one]⟩

def rootPeriod (i : I) (y : p.f₁.ker) : w.ker :=
  ⟨t.root i y.val,by rw [MonoidHom.mem_ker,e.root,show p.f₁ y.val = 1 from y.property,map_one]⟩

def corootPeriod (i : I) (x : w.ker) : p.f₀.ker :=
  ⟨t.coroot i x.val,by rw [MonoidHom.mem_ker,e.coroot,show w x.val = 1 from x.property,map_one]⟩

variable [MulDistribMulAction G M] {X : TorusComplex G T W} {c : G →* MulAut H}
  {m : s.Coordinates c X} {E : TorusLogCup X p M} {χ : w.ker →* H →* M}

/-- Root and coroot evaluations on the original complex. -/
structure Duality (e : Exponential t r p w) (m : s.Coordinates c X)
    (E : TorusLogCup X p M) (χ : w.ker →* H →* M) : Prop where
  equiv : ∀ g x y, χ (e.scalar g x) (c g y) = g • χ x y
  left : ∀ i v u, E.left v (m.coroot i u) = χ (e.rootPeriod i v) u
  right : ∀ i u v, E.right (e.corootPeriod i u) v = χ u (m.root i v)

variable {e} (D : e.Duality m E χ)

namespace Duality
include D

theorem reorient (l : I → Bool) : (e.reorient l).Duality (m.reorient l) E χ where
  equiv := D.equiv
  left i v u := by
    by_cases h : l i = true
    · have he : (e.reorient l).rootPeriod i v = (e.rootPeriod i v)⁻¹ := by
        apply Subtype.ext
        simp [rootPeriod,Coordinates.reorient,h]
      rw [he]
      simp [Coordinates.reorient,h,D.left]
    · have he : (e.reorient l).rootPeriod i v = e.rootPeriod i v := by
        apply Subtype.ext
        simp [rootPeriod,Coordinates.reorient,h]
      rw [he]
      simp [Coordinates.reorient,h,D.left]
  right i u v := by
    by_cases h : l i = true
    · have he : (e.reorient l).corootPeriod i u = (e.corootPeriod i u)⁻¹ := by
        apply Subtype.ext
        simp [corootPeriod,Coordinates.reorient,h]
      rw [he]
      simp [Coordinates.reorient,h,D.right]
    · have he : (e.reorient l).corootPeriod i u = e.corootPeriod i u := by
        apply Subtype.ext
        simp [corootPeriod,Coordinates.reorient,h]
      rw [he]
      simp [Coordinates.reorient,h,D.right]

variable [Fintype I]

theorem left_product (l : I → Bool) (v : p.f₁.ker) (u : I → H) :
    E.left v (m.changeProduct l u) = ∏ i, χ (if l i then e.rootPeriod i v else 1) (u i) := by
  simp only [Coordinates.changeProduct,MonoidHom.coe_mk,OneHom.coe_mk,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split <;> simp [D.left]

theorem right_product (l : I → Bool) (u : I → w.ker) (v : W) :
    E.right (∏ i, if l i then e.corootPeriod i (u i) else 1) v =
      ∏ i, χ (u i) (m.changeValues l v i) := by
  rw [map_prod,MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Coordinates.changeValues,MonoidHom.coe_mk,OneHom.coe_mk]
  split <;> simp [D.right]

theorem auxiliary (g : G) (x : I → w.ker) (y : I → H) :
    (∏ i, χ (e.scalar g (x (s.back g i))) (s.act c g y i)) = g • ∏ i, χ (x i) (y i) := by
  rw [← Equiv.prod_comp (s.back g) (fun i => χ (x i) (y i)),Finset.smul_prod']
  exact Finset.prod_congr rfl fun _ _ => D.equiv _ _ _

omit D in
theorem extra_act₁ (g : G) (x : e.full.f₁.ker) (i : I) :
    extra (act₁ e.full g x) i = e.scalar g (extra x (s.back g i)) /
      (if s.neg g i then e.rootPeriod i (act₁ p g (base x)) else 1) := by
  apply Subtype.ext
  change b g (x.val.2 (s.back g i)) * (if s.neg g i then
    (t.root i (L.act₁ g x.val.1))⁻¹ else 1) = _
  split <;> simp [scalar,extra,rootPeriod,base,act₁,div_eq_mul_inv]

omit D in
theorem base_act₀ (g : G) (x : e.full.f₀.ker) :
    base (act₀ e.full g x) = act₀ p g (base x) /
      ∏ i, if s.neg g i then e.corootPeriod i (e.scalar g (extra x (s.back g i))) else 1 := by
  apply Subtype.ext
  change L.act₀ g x.val.1 * (t.inversion g (s.act b g x.val.2))⁻¹ = _
  rw [div_eq_mul_inv,Subgroup.coe_mul,Subgroup.coe_inv]
  apply congrArg (L.act₀ g x.val.1 * ·)
  apply congrArg Inv.inv
  change t.inversion g (s.act b g x.val.2) = p.f₀.ker.subtype (∏ i,
    if s.neg g i then e.corootPeriod i (e.scalar g (extra x (s.back g i))) else 1)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split <;> rfl

theorem left_equivariant (g : G) (x : e.full.f₁.ker) (y : T × (I → H)) :
    pair E.left χ (act₁ e.full g x) (m.common.full.act₀ g y) = g • pair E.left χ x y := by
  erw [pair_apply,pair_apply]
  change E.left (act₁ p g (base x)) (X.act₀ g y.1 * (m.changeProduct (s.neg g) (s.act c g y.2))⁻¹) /
    (∏ i, χ (extra (act₁ e.full g x) i) (s.act c g y.2 i)) = _
  rw [← div_eq_mul_inv]
  simp only [extra_act₁,map_div,MonoidHom.div_apply,Finset.prod_div_distrib]
  rw [D.left_product,div_div_div_cancel_right,E.eq_left,D.auxiliary,smul_div']

theorem right_equivariant (g : G) (x : e.full.f₀.ker) (y : W × (I → H)) :
    pair E.right χ (act₀ e.full g x) (m.common.full.act₁ g y) = g • pair E.right χ x y := by
  erw [pair_apply,pair_apply,base_act₀]
  have hy : (m.common.full.act₁ g y).2 = s.act c g y.2 / m.changeValues (s.neg g) (X.act₁ g y.1) := by
    funext i
    change s.act c g y.2 i * (if s.neg g i then (m.root i (X.act₁ g y.1))⁻¹ else 1) = _
    split <;> simp [Coordinates.changeValues, *, div_eq_mul_inv]
  rw [hy]
  have he (i : I) : extra (act₀ e.full g x) i = e.scalar g (extra x (s.back g i)) := rfl
  simp only [he,Pi.div_apply,map_div,MonoidHom.div_apply,Finset.prod_div_distrib]
  rw [D.right_product]
  change E.right (act₀ p g (base x)) (X.act₁ g y.1) / _ / _ = _
  erw [div_div_div_cancel_right,E.eq_right,D.auxiliary,smul_div']

/-- The cup on the enlarged complex, retaining the original pairing on
the base and dividing by the product of scalar evaluations. -/
def cup : TorusLogCup m.common.full e.full M where
  left := pair E.left χ
  right := pair E.right χ
  eq_left := D.left_equivariant
  eq_right := D.right_equivariant
  adj x y := by
    exact congrArg (fun z => z / ∏ i, χ (extra x i) (y.2 i)) (E.adj (base x) y.1)

end Duality
end Langlands.Endoscopy.Weighted.RootSigns.Exponential
