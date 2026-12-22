import Langlands.Endoscopy.Weighted.TorusCupBoundary
import Langlands.Endoscopy.Weighted.TorusLogarithm

/-! # Evaluation of the exponential boundary for a torus complex -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal groupCohomology TorusLogarithm

variable {Γ M U V A B R S : Type*} [Group Γ] [CommGroup M] [MulDistribMulAction Γ M]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex Γ U V} {L : TorusComplex Γ A B} {Y : TorusComplex Γ R S}
  {p : L.Map Y}

/-- Evaluate periods as characters of the geometric groups in opposite degrees. -/
structure TorusLogCup (X : TorusComplex Γ U V) (p : L.Map Y) (M : Type*) [CommGroup M]
    [MulDistribMulAction Γ M] where
  left : p.f₁.ker →* U →* M
  right : p.f₀.ker →* V →* M
  eq_left : ∀ g a u, left (act₁ p g a) (X.act₀ g u) = g • left a u
  eq_right : ∀ g a v, right (act₀ p g a) (X.act₁ g v) = g • right a v
  adj : ∀ a u, left (d p a) u = right a (X.d u)

namespace TorusLogCup
variable (E : TorusLogCup X p M) {z z' : (Γ → R) × S}
  (t : TorusLogarithm p z) (hz : Y.IsCycle z)

def boundary : TorusCupBoundary X M where
  b g := (E.left (t.b hz g)).comp (X.act₀ g).toMonoidHom
  c g h := (E.right (t.c hz g h)).comp (X.act₁ (g * h)).toMonoidHom
  first g h u := by
    change E.left (t.b hz (g * h)) (X.act₀ (g * h) u) =
      E.left (t.b hz g) (X.act₀ g (X.act₀ h u)) * g • E.left (t.b hz h) (X.act₀ h u) *
        E.right (t.c hz g h) (X.act₁ (g * h) (X.d u))
    rw [t.first, map_mul, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, E.adj,
      X.equivariant, map_mul X.act₀, MulAut.mul_apply, E.eq_left]
  second g h k v := by
    change E.right (t.c hz (g * h) k) (X.act₁ (g * h * k) v) *
        E.right (t.c hz g h) (X.act₁ (g * h) (X.act₁ k v)) =
      g • E.right (t.c hz h k) (X.act₁ (h * k) v) *
        E.right (t.c hz g (h * k)) (X.act₁ (g * (h * k)) v)
    rw [← MulAut.mul_apply, ← map_mul X.act₁, ← MonoidHom.mul_apply,
      ← map_mul, t.second, map_mul, MonoidHom.mul_apply, mul_assoc g h k,
      map_mul X.act₁ g, MulAut.mul_apply, E.eq_right]

def change (u : TorusLogarithm p z) : (E.boundary t hz).Change (E.boundary u hz) where
  m := E.left (t.diff₁ u)
  l g := (E.right (t.diff₀ u g)).comp (X.act₁ g).toMonoidHom
  first g x := by
    change E.left (u.b hz g) (X.act₀ g x) / E.left (t.b hz g) (X.act₀ g x) =
      g • E.left (t.diff₁ u) x / E.left (t.diff₁ u) (X.act₀ g x) /
        E.right (t.diff₀ u g) (X.act₁ g (X.d x))
    rw [← MonoidHom.div_apply, ← map_div, t.diff_b, map_div, map_div, MonoidHom.div_apply,
      MonoidHom.div_apply, E.eq_left, E.adj, X.equivariant]
  second g h v := by
    change E.right (u.c hz g h) (X.act₁ (g * h) v) / E.right (t.c hz g h) (X.act₁ (g * h) v) =
      g • E.right (t.diff₀ u h) (X.act₁ h v) / E.right (t.diff₀ u (g * h)) (X.act₁ (g * h) v) *
        E.right (t.diff₀ u g) (X.act₁ g (X.act₁ h v))
    rw [← MonoidHom.div_apply, ← map_div, t.diff_c, map_mul, map_div, MonoidHom.mul_apply,
      MonoidHom.div_apply, map_mul X.act₁, MulAut.mul_apply, E.eq_right]

theorem cup_mul (u : TorusLogarithm p z') (hz' : Y.IsCycle z') (h : Y.IsCycle (z * z'))
    (x : (Γ → U) × V) :
    (E.boundary (t.mul u) h).cup x = (E.boundary t hz).cup x * (E.boundary u hz').cup x := by
  funext gh
  simp only [boundary, TorusCupBoundary.cup, Pi.mul_apply, MonoidHom.comp_apply,
    t.mul_b hz u hz', t.mul_c hz u hz', map_mul E.left, map_mul E.right, MonoidHom.mul_apply]
  exact mul_mul_mul_comm _ _ _ _

theorem cup_shift (a : A) (h : Y.IsCycle (z * Y.boundary (p.f₀ a))) (x : (Γ → U) × V) :
    (E.boundary (t.shift a) h).cup x = (E.boundary t hz).cup x := by
  funext gh
  simp only [boundary, TorusCupBoundary.cup, t.shift_b hz, t.shift_c hz]

end TorusLogCup

section Pairing
variable {G N : Type} [Group G] [CommGroup N] [MulDistribMulAction G N]
  {C : TorusComplex G U V} {D : TorusComplex G A B} {Z : TorusComplex G R S}
  {e : D.Map Z}

theorem TorusCupBoundary.value_congr {P : TorusCupBoundary C N} {P' : TorusCupBoundary D N}
    {x : (G → U) × V} {y : (G → A) × B} (hx : C.IsCycle x) (hy : D.IsCycle y)
    (h : P.cup x = P'.cup y) : P.value hx = P'.value hy := by
  unfold TorusCupBoundary.value
  apply congrArg
  apply Subtype.ext
  exact congrArg (fun f : G × G → N => Additive.ofMul ∘ f) h

theorem TorusCupBoundary.value_mul {B B' B'' : TorusCupBoundary C N}
    {x x' x'' : (G → U) × V} (hx : C.IsCycle x) (hx' : C.IsCycle x') (hx'' : C.IsCycle x'')
    (h : B''.cup x'' = B.cup x * B'.cup x') :
    B''.value hx'' = B.value hx + B'.value hx' := by
  unfold TorusCupBoundary.value
  rw [← map_add]
  apply congrArg
  apply Subtype.ext
  exact congrArg (fun f : G × G → N => Additive.ofMul ∘ f) h

namespace TorusLogCup
variable (E : TorusLogCup C e N) (h₀ : Function.Surjective e.f₀) (h₁ : Function.Surjective e.f₁)
  (ι : H2 (Rep.ofMulDistribMulAction G N) →+ Additive ℂˣ)
  {x : (G → U) × V} {z : (G → R) × S}

def lift (z : (G → R) × S) : TorusLogarithm e z where
  l g := (h₀ (z.1 g)).choose
  s := (h₁ z.2).choose
  exp_l g := (h₀ (z.1 g)).choose_spec
  exp_s := (h₁ z.2).choose_spec

open Classical in
def pair (x : (G → U) × V) (z : (G → R) × S) : ℂˣ :=
  if h : C.IsCycle x ∧ Z.IsCycle z then
    Additive.toMul (ι ((E.boundary (lift h₀ h₁ z) h.2).value h.1))
  else 1

theorem pair_eq (t : TorusLogarithm e z) (hx : C.IsCycle x) (hz : Z.IsCycle z) :
    E.pair h₀ h₁ ι x z = Additive.toMul (ι ((E.boundary t hz).value hx)) := by
  rw [pair, dite_eq_left (And.intro hx hz), (E.change t hz (lift h₀ h₁ z)).value_eq hx]

/-- Pair by the exponential boundary and a character of the second cohomology group. -/
def pairing : TorusComplex.Pairing C Z where
  pair := E.pair h₀ h₁ ι
  mul_left x y z hx hy h hz := by
    let t := lift h₀ h₁ z
    rw [E.pair_eq h₀ h₁ ι t h hz, E.pair_eq h₀ h₁ ι t hx hz, E.pair_eq h₀ h₁ ι t hy hz,
      TorusCupBoundary.value_mul hx hy h ((E.boundary t hz).cup_mul x y), map_add, toMul_add]
  mul_right x z w hx hz hw h := by
    let t := lift h₀ h₁ z
    let u := lift h₀ h₁ w
    rw [E.pair_eq h₀ h₁ ι (t.mul u) hx h, E.pair_eq h₀ h₁ ι t hx hz, E.pair_eq h₀ h₁ ι u hx hw,
      TorusCupBoundary.value_mul hx hx hx (E.cup_mul t hz u hw h x), map_add, toMul_add]
  change_left x z a hx hz h := by
    let t := lift h₀ h₁ z
    rw [E.pair_eq h₀ h₁ ι t h hz, E.pair_eq h₀ h₁ ι t hx hz,
      (E.boundary t hz).value_change hx a h]
  change_right x z a hx hz h := by
    obtain ⟨u, rfl⟩ := h₀ a
    let t := lift h₀ h₁ z
    rw [E.pair_eq h₀ h₁ ι (t.shift u) hx h, E.pair_eq h₀ h₁ ι t hx hz]
    rw [TorusCupBoundary.value_congr hx hx (E.cup_shift t hz u h x)]

end TorusLogCup
end Pairing
end Langlands.Endoscopy.Weighted
