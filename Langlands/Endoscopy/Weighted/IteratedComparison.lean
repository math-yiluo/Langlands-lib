import Langlands.Endoscopy.Weighted.PositiveRestriction

/-! # Comparing cycles after iterated enlargement -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy

namespace Principal.TorusComplex.Map
variable {Γ A B C D E F : Type*} [Group Γ] [CommGroup A] [CommGroup B]
  [CommGroup C] [CommGroup D] [CommGroup E] [CommGroup F]
  {X : TorusComplex Γ A B} {Y : TorusComplex Γ C D} {Z : TorusComplex Γ E F}
  (m : X.Map Y) (n : Y.Map Z)

/-- Compose the two maps in cochain order. -/
def followedBy : X.Map Z where
  f₀ := n.f₀.comp m.f₀
  f₁ := n.f₁.comp m.f₁
  eq₀ g x := (congrArg n.f₀ (m.eq₀ g x)).trans (n.eq₀ g _)
  eq₁ g x := (congrArg n.f₁ (m.eq₁ g x)).trans (n.eq₁ g _)
  comm x := (congrArg n.f₁ (m.comm x)).trans (n.comm _)
  regular _ h := n.regular _ (m.regular _ h)

theorem push_followedBy (x : (Γ → A) × B) : (m.followedBy n).push x = n.push (m.push x) := rfl

theorem push_mul (x y : (Γ → A) × B) : m.push (x * y) = m.push x * m.push y :=
  Prod.ext (funext fun g => map_mul m.f₀ (x.1 g) (y.1 g)) (map_mul m.f₁ _ _)

end Principal.TorusComplex.Map

namespace Weighted.TorusEnlargement
open Principal WeylCup

variable {Γ G U V A : Type*} [Group Γ] [Group G] [CommGroup U] [CommGroup V]
  [CommGroup A] {C : TorusComplex G U V} (E : TorusEnlargement C A) (π : Γ →* G)

/-- The boundary in the original cocharacter group leaves the auxiliary
point fixed. The cycle equation then determines the auxiliary cochain. -/
theorem compare_first {x y : (Γ → U × A) × (V × A)}
    (hx : (restrict π E.full).IsCycle x) (hy : (restrict π E.full).IsCycle y)
    (hp : x.2.2 = y.2.2) (u : U)
    (h₀ : ∀ g, (x.1 g).1 = (y.1 g).1 * (u⁻¹ * C.act₀ (π g) u))
    (h₁ : x.2.1 = y.2.1 * C.d u) :
    x = y * (restrict π E.full).boundary (u,1) := by
  refine Prod.ext (funext fun g => Prod.ext ?_ ?_) (Prod.ext h₁ ?_)
  · change (x.1 g).1 = (y.1 g).1 * (u⁻¹ * (C.act₀ (π g) u * E.left (π g) 1))
    rw [map_one,mul_one,h₀]
  · change (x.1 g).2 = (y.1 g).2 * ((1 : A)⁻¹ * E.act (π g) 1)
    rw [Positive.Transport.auxiliary hx, Positive.Transport.auxiliary hy, hp, h₁,
      map_mul,E.kills,map_one,inv_one,one_mul,mul_one,mul_one]
  · exact hp.trans (mul_one _).symm

variable {K L : Type*} [CommGroup K] {a : G →* MulAut K} {o : RootOrientation G L}
  [Fintype o.pos] (t : o.Evaluation a C) (D : (G → o.pos → K) → Prop) (hD : D 1)

/-- In two steps, the two auxiliary points together determine both
auxiliary cochains. The boundary is still supported in the original group. -/
theorem compare_iterated {x y : (Γ → (U × A) × (o.pos → K)) × ((V × A) × (o.pos → K))}
    (hx : (restrict π ((t.onFull E).coordinates.enlarge D hD).full).IsCycle x)
    (hy : (restrict π ((t.onFull E).coordinates.enlarge D hD).full).IsCycle y)
    (hp : x.2.1.2 = y.2.1.2) (hq : x.2.2 = y.2.2) (u : U)
    (h₀ : ∀ g, (x.1 g).1.1 = (y.1 g).1.1 * (u⁻¹ * C.act₀ (π g) u))
    (h₁ : x.2.1.1 = y.2.1.1 * C.d u) :
    x = y * (restrict π ((t.onFull E).coordinates.enlarge D hD).full).boundary ((u,1),1) := by
  let f := E.associate π t D hD
  let m := E.unassociate π t D hD
  have he := (E.combine (t.coordinates.enlarge D hD)).compare_first π
    (f.cycle hx) (f.cycle hy) (Prod.ext hp hq) u h₀ h₁
  have h := congrArg m.push he
  rw [m.push_mul, m.boundary] at h
  exact h

section
variable {H R S B I J : Type*} [Group H] [CommGroup R] [CommGroup S] [CommGroup B]
  [Fintype I] [Fintype J] {Z : TorusComplex H R S} {F : TorusEnlargement Z B}
  {b : H →* MulAut K} (ι : Γ →* H) (e : E.Positive a I) (f : F.Positive b J)
  (d : (e.sum (ofSigns t.coordinates D hD)).Selection)
  (m : d.positive.Transport f π ι) (n : f.Transport d.positive ι π)

/-- Reassociate the two enlargements, discard redundant coordinates,
then transport the retained family. -/
def forward : (restrict π ((t.onFull E).coordinates.enlarge D hD).full).Map
    (restrict ι F.full) :=
  ((E.associate π t D hD).followedBy (d.projection π)).followedBy m.lift

/-- Transport in the opposite direction, insert unit coordinates and
restore the two successive enlargements. -/
def backward : (restrict ι F.full).Map
    (restrict π ((t.onFull E).coordinates.enlarge D hD).full) :=
  (n.lift.followedBy (d.inclusion π)).followedBy (E.unassociate π t D hD)

variable {x : (Γ → (U × A) × (o.pos → K)) × ((V × A) × (o.pos → K))}
  {y : (Γ → R × B) × (S × B)}
  (hx : (restrict π ((t.onFull E).coordinates.enlarge D hD).full).IsCycle x)
  (hy : (restrict ι F.full).IsCycle y)
  (hp : x.2.1.2 = 1) (hq : x.2.2 = 1) (hr : y.2.2 = 1)

include hx hy hp hq hr in
theorem forward_boundary (u : R)
    (h₀ : ∀ g, m.base.f₀ (x.1 g).1.1 = (y.1 g).1 * (u⁻¹ * Z.act₀ (ι g) u))
    (h₁ : m.base.f₁ x.2.1.1 = y.2.1 * Z.d u) :
    (E.forward π t D hD ι e f d m).push x = y * (restrict ι F.full).boundary (u,1) := by
  refine F.compare_first ι ((E.forward π t D hD ι e f d m).cycle hx) hy ?_ u h₀ h₁
  change m.aux (d.project (x.2.1.2,x.2.2)) = y.2.2
  rw [show (x.2.1.2,x.2.2) = 1 from Prod.ext hp hq,map_one,map_one,hr]

include hx hy hp hq hr in
theorem backward_boundary (u : U)
    (h₀ : ∀ g, (x.1 g).1.1 = n.base.f₀ (y.1 g).1 * (u⁻¹ * C.act₀ (π g) u))
    (h₁ : x.2.1.1 = n.base.f₁ y.2.1 * C.d u) :
    x = (E.backward π t D hD ι e f d n).push y *
      (restrict π ((t.onFull E).coordinates.enlarge D hD).full).boundary ((u,1),1) := by
  refine E.compare_iterated π t D hD hx ((E.backward π t D hD ι e f d n).cycle hy)
    ?_ ?_ u h₀ h₁
  · change x.2.1.2 = (d.extend (n.aux y.2.2)).1
    rw [hr,map_one,map_one,hp]
    rfl
  · change x.2.2 = (d.extend (n.aux y.2.2)).2
    rw [hr,map_one,map_one,hq]
    rfl
end

end Weighted.TorusEnlargement
end Langlands.Endoscopy
