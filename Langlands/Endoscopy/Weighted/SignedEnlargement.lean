import Langlands.Endoscopy.Weighted.WeylEnlargement

/-! # Adjoining coordinates indexed by pairs of opposite roots -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal

variable {G I K U V : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]

/-- The action on unoriented pairs and the sign of the preimage of each
chosen positive root. -/
structure RootSigns (G I : Type*) [Group G] where
  perm : G →* Equiv.Perm I
  neg : G → I → Bool
  one : ∀ i, neg 1 i = false
  mul : ∀ g h i, neg (g * h) i = xor (neg g i) (neg h ((perm g).symm i))

namespace RootSigns
variable (s : RootSigns G I)

def back (g : G) := (s.perm g).symm

@[simp] theorem back_one (i : I) : s.back 1 i = i := by simp [back]; rfl

theorem back_mul (g h : G) (i : I) : s.back (g * h) i = s.back h (s.back g i) := by
  simp [back]
  rfl

variable (a : G →* MulAut K)

/-- The auxiliary coordinates are permuted without signs. -/
def act : G →* MulAut (I → K) where
  toFun g :=
    { toFun := fun x i => a g (x (s.back g i))
      invFun := fun x i => a g⁻¹ (x (s.back g⁻¹ i))
      left_inv := by
        intro x
        funext i
        dsimp only
        rw [← back_mul, inv_mul_cancel, back_one, map_inv, MulAut.inv_apply_self]
      right_inv := by
        intro x
        funext i
        dsimp only
        rw [← back_mul, mul_inv_cancel, back_one, map_inv, MulAut.apply_inv_self]
      map_mul' := by intro x y; funext i; simp }
  map_one' := by ext x i; simp
  map_mul' := by intro g h; ext x i; simp [back_mul]

theorem act_apply (g : G) (x : I → K) (i : I) : s.act a g x i = a g (x (s.back g i)) := rfl

variable (C : TorusComplex G U V)

/-- Coroots and roots, including any multiplicities in their definitions.
Each changes sign at precisely the given inversions. -/
structure Coordinates where
  coroot : I → K →* U
  root : I → V →* K
  killed : ∀ i t, C.d (coroot i t) = 1
  kills : ∀ i u, root i (C.d u) = 1
  coroot_eq : ∀ g i t, C.act₀ g (coroot (s.back g i) t) =
    if s.neg g i then (coroot i (a g t))⁻¹ else coroot i (a g t)
  root_eq : ∀ g i v, root i (C.act₁ g v) =
    if s.neg g i then (a g (root (s.back g i) v))⁻¹ else a g (root (s.back g i) v)

namespace Coordinates
variable {s a C} (r : s.Coordinates a C) [Fintype I]

def inversion (g : G) : (I → K) →* U where
  toFun x := ∏ i, if s.neg g i then r.coroot i (x i) else 1
  map_one' := by simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split <;> simp

def left (g : G) : (I → K) →* U := ((r.inversion g).comp (s.act a g).toMonoidHom)⁻¹

omit [Fintype I] in
def right (g : G) : V →* (I → K) where
  toFun v i := if s.neg g i then (r.root i (C.act₁ g v))⁻¹ else 1
  map_one' := by funext i; simp
  map_mul' v w := by funext i; simp only [Pi.mul_apply]; split <;> simp [mul_comm]

theorem left_mul (g h : G) (x : I → K) :
    r.left (g * h) x = C.act₀ g (r.left h x) * r.left g (s.act a h x) := by
  simp only [left, MonoidHom.inv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv,
    ← mul_inv, inv_inj]
  change (∏ i, if s.neg (g * h) i then r.coroot i (s.act a (g * h) x i) else 1) =
    C.act₀ g (∏ i, if s.neg h i then r.coroot i (s.act a h x i) else 1) *
      ∏ i, if s.neg g i then r.coroot i (s.act a g (s.act a h x) i) else 1
  rw [map_prod, ← Equiv.prod_comp (s.back g) (fun i =>
    C.act₀ g (if s.neg h i then r.coroot i (s.act a h x i) else 1)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [s.mul, map_mul, MulAut.mul_apply, act_apply s a g, apply_ite (C.act₀ g), map_one,
    r.coroot_eq]
  change (if xor (s.neg g i) (s.neg h (s.back g i)) then _ else _) = _
  cases hg : s.neg g i <;> cases hh : s.neg h (s.back g i) <;> simp

omit [Fintype I] in
theorem right_mul (g h : G) (v : V) :
    r.right (g * h) v = s.act a g (r.right h v) * r.right g (C.act₁ h v) := by
  funext i
  simp only [right, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, act_apply]
  rw [s.mul, map_mul, MulAut.mul_apply, r.root_eq g]
  change (if xor (s.neg g i) (s.neg h (s.back g i)) then _ else _) = _
  cases hg : s.neg g i <;> cases hh : s.neg h (s.back g i) <;> simp

/-- Impose regularity separately on the original and the auxiliary cochains. -/
def enlarge (P : (G → I → K) → Prop) (hP : P 1) : TorusEnlargement C (I → K) where
  act := s.act a
  left := r.left
  right := r.right
  left_one := by intro x; simp [left, inversion, s.one]
  right_one := by intro v; funext i; simp [right, s.one]
  left_mul := r.left_mul
  right_mul := r.right_mul
  killed := by intro g x; simp [left, inversion, map_prod, apply_ite C.d, r.killed]
  kills := by
    intro g u
    funext i
    simp [right, ← C.equivariant, r.kills]
  regular f := C.regular (fun g => (f g).1) ∧ P (fun g => (f g).2)
  reg _ h := ⟨h, hP⟩

variable {x : (G → U) × V} (t : I → K)

def opposite (v : V) (i : I) : K := t i / r.root i v

/-- Transport of the positive values to the opposite values on inversions. -/
def Lifts (v : V) : Prop :=
  ∀ g i, a g (t (s.back g i)) = if s.neg g i then r.opposite t v i else t i

variable (hx : C.IsCycle x) (ht : r.Lifts t x.2)

include hx in
omit [Fintype I] in
theorem root_fixed (g : G) (i : I) : r.root i (C.act₁ g x.2) = r.root i x.2 := by
  have h := r.kills i (x.1 g)
  rw [hx.2.2, map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

include hx ht

omit [Fintype I] in
theorem act_opposite (g : G) (i : I) :
    s.act a g (r.opposite t x.2) i = if s.neg g i then t i else r.opposite t x.2 i := by
  have he := r.root_fixed hx g i
  rw [r.root_eq] at he
  rw [act_apply, opposite, map_div, ht g i]
  cases hn : s.neg g i <;> simp [hn, opposite] at he ⊢
  · rw [he]
  · rw [← he, div_inv_eq_mul, mul_div_cancel_right]

omit [Fintype I] in
theorem point_fixed (g : G) :
    s.act a g (r.opposite t x.2) * r.right g x.2 = r.opposite t x.2 := by
  funext i
  rw [Pi.mul_apply, r.act_opposite t hx ht]
  simp only [right, MonoidHom.coe_mk, OneHom.coe_mk, r.root_fixed hx]
  split <;> simp [opposite, div_eq_mul_inv]

theorem left_opposite (g : G) : r.left g (r.opposite t x.2) = (r.inversion g t)⁻¹ := by
  simp only [left, MonoidHom.inv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, inv_inj,
    inversion, MonoidHom.coe_mk, OneHom.coe_mk]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [r.act_opposite t hx ht]
  split <;> rfl

variable {P : (G → I → K) → Prop} (hP : P 1)
  (h₀ : C.regular (fun g => x.1 g * r.inversion g t)) (h₁ : P (fun g => r.right g x.2))

def pointLift (hx : C.IsCycle x) (ht : r.Lifts t x.2) (hP : P 1)
    (h₀ : C.regular (fun g => x.1 g * r.inversion g t)) (h₁ : P (fun g => r.right g x.2)) :
    (r.enlarge P hP).PointLift x where
  a := r.opposite t x.2
  fixed := r.point_fixed t hx ht
  regular := by
    refine And.intro ?_ ?_
    · change C.regular (fun g => x.1 g / r.left g (r.opposite t x.2))
      simpa only [r.left_opposite t hx ht, div_inv_eq_mul] using h₀
    · change P (fun g => r.opposite t x.2 / s.act a g (r.opposite t x.2))
      have e (g : G) : r.opposite t x.2 / s.act a g (r.opposite t x.2) = r.right g x.2 :=
        div_eq_iff_eq_mul'.mpr (r.point_fixed t hx ht g).symm
      simp only [e]
      exact h₁

theorem pointLift_apply (g : G) :
    (r.pointLift t hx ht hP h₀ h₁).representative.1 g =
      (x.1 g * r.inversion g t, r.right g x.2) := by
  rw [TorusEnlargement.PointLift.cochain]
  change (x.1 g / r.left g (r.opposite t x.2), r.right g x.2) = _
  rw [r.left_opposite t hx ht, div_inv_eq_mul]

end Coordinates
end RootSigns
end Langlands.Endoscopy.Weighted
