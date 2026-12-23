import Langlands.Endoscopy.Weighted.PositiveCoordinates

/-! # Transport of an enlarged complex using positive representatives -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusEnlargement.Positive
open Principal WeylCup

variable {Γ G H U V R S A B K I J : Type*} [Group Γ] [Group G] [Group H]
  [CommGroup U] [CommGroup V] [CommGroup R] [CommGroup S] [CommGroup A] [CommGroup B]
  [CommGroup K] [Fintype I] [Fintype J]
  {C : TorusComplex G U V} {D : TorusComplex H R S}
  {E : TorusEnlargement C A} {F : TorusEnlargement D B}
  {a : G →* MulAut K} {b : H →* MulAut K}
  (e : E.Positive a I) (f : F.Positive b J) (π : Γ →* G) (ι : Γ →* H)

/-- Identification of positive representatives respecting signs and the two
families of evaluations along a map of base complexes. -/
structure Transport where
  base : (restrict π C).Map (restrict ι D)
  index : I ≃ J
  scalar : ∀ γ t, a (π γ) t = b (ι γ) t
  back : ∀ γ i, index (e.back (π γ) i) = f.back (ι γ) (index i)
  neg : ∀ γ i, e.neg (π γ) i = f.neg (ι γ) (index i)
  coroot : ∀ i t, base.f₀ (e.coroot i t) = f.coroot (index i) t
  root : ∀ i v, e.root i v = f.root (index i) (base.f₁ v)

namespace Transport
variable {e f π ι} (m : e.Transport f π ι)

/-- Reindex the auxiliary coordinates in both degrees. -/
def aux : A ≃* B :=
  (e.equiv.trans (MulEquiv.arrowCongr m.index (MulEquiv.refl K))).trans f.equiv.symm

theorem aux_apply (x : A) (i : I) : f.equiv (m.aux x) (m.index i) = e.equiv x i := by
  change f.equiv (f.equiv.symm (fun j => e.equiv x (m.index.symm j))) (m.index i) = _
  rw [MulEquiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem act (γ : Γ) (x : A) : m.aux (E.act (π γ) x) = F.act (ι γ) (m.aux x) := by
  apply f.equiv.injective
  funext j
  obtain ⟨i,rfl⟩ := m.index.surjective j
  rw [m.aux_apply, e.act, f.act, ← m.back, m.aux_apply, m.scalar]

theorem left (γ : Γ) (x : A) : m.base.f₀ (E.left (π γ) x) = F.left (ι γ) (m.aux x) := by
  rw [e.left, f.left, map_inv, map_prod, ← m.act]
  congr 1
  refine Fintype.prod_equiv m.index _ _ fun i => ?_
  rw [m.aux_apply, m.neg]
  split
  · exact m.coroot _ _
  · exact map_one _

theorem right (γ : Γ) (v : V) : m.aux (E.right (π γ) v) = F.right (ι γ) (m.base.f₁ v) := by
  apply f.equiv.injective
  funext j
  obtain ⟨i,rfl⟩ := m.index.surjective j
  have h : m.base.f₁ (C.act₁ (π γ) v) = D.act₁ (ι γ) (m.base.f₁ v) := m.base.eq₁ γ v
  rw [m.aux_apply, e.right, f.right, m.neg, m.root, h]

/-- The lifted map preserves both triangular actions and the differential. -/
def lift : (restrict π E.full).Map (restrict ι F.full) where
  f₀ := m.base.f₀.prodMap m.aux.toMonoidHom
  f₁ := m.base.f₁.prodMap m.aux.toMonoidHom
  eq₀ γ x := by
    refine Prod.ext ?_ (m.act γ x.2)
    have h : m.base.f₀ (C.act₀ (π γ) x.1) = D.act₀ (ι γ) (m.base.f₀ x.1) := m.base.eq₀ γ x.1
    exact (map_mul m.base.f₀ _ _).trans (congrArg₂ (· * ·) h (m.left γ x.2))
  eq₁ γ y := by
    refine Prod.ext (m.base.eq₁ γ y.1) ?_
    exact (map_mul m.aux _ _).trans (congrArg₂ (· * ·) (m.act γ y.2) (m.right γ y.1))
  comm x := Prod.ext (m.base.comm x.1) rfl
  regular _ _ := trivial

/-- The auxiliary cochain is forced by the point component of a cycle. -/
theorem auxiliary {x : (Γ → U × A) × (V × A)} (hx : (restrict π E.full).IsCycle x) (g : Γ) :
    (x.1 g).2 = x.2.2⁻¹ * (E.act (π g) x.2.2 * E.right (π g) x.2.1) :=
  congrArg Prod.snd (hx.2.2 g)

/-- When both auxiliary point coordinates are one, it suffices to compare
only the original components up to a boundary. -/
theorem push_eq {x : (Γ → U × A) × (V × A)} {y : (Γ → R × B) × (S × B)}
    (hx : (restrict π E.full).IsCycle x) (hy : (restrict ι F.full).IsCycle y)
    (hx₁ : x.2.2 = 1) (hy₁ : y.2.2 = 1)
    (u : R) (h₀ : ∀ γ, m.base.f₀ (x.1 γ).1 = (y.1 γ).1 * (u⁻¹ * D.act₀ (ι γ) u))
    (h₁ : m.base.f₁ x.2.1 = y.2.1 * D.d u) :
    m.lift.push x = y * (restrict ι F.full).boundary (u, 1) := by
  refine Prod.ext (funext fun γ => Prod.ext ?_ ?_) (Prod.ext h₁ ?_)
  · change m.base.f₀ (x.1 γ).1 = (y.1 γ).1 * (u⁻¹ * (D.act₀ (ι γ) u * F.left (ι γ) 1))
    rw [map_one, mul_one, h₀]
  · change m.aux (x.1 γ).2 = (y.1 γ).2 * ((1 : B)⁻¹ * F.act (ι γ) 1)
    rw [auxiliary hx, auxiliary hy, hx₁, hy₁]
    simp only [map_one, inv_one, one_mul, mul_one, m.right, h₁, map_mul, F.kills]
  · change m.aux x.2.2 = y.2.2 * 1
    rw [hx₁, hy₁, map_one, one_mul]

/-- The reverse equality, with the boundary on the transported parameter. -/
theorem eq_push {x : (Γ → U × A) × (V × A)} {y : (Γ → R × B) × (S × B)}
    (hx : (restrict π E.full).IsCycle x) (hy : (restrict ι F.full).IsCycle y)
    (hx₁ : x.2.2 = 1) (hy₁ : y.2.2 = 1)
    (u : R) (h₀ : ∀ γ, (y.1 γ).1 = m.base.f₀ (x.1 γ).1 * (u⁻¹ * D.act₀ (ι γ) u))
    (h₁ : y.2.1 = m.base.f₁ x.2.1 * D.d u) :
    y = m.lift.push x * (restrict ι F.full).boundary (u, 1) := by
  have he := m.push_eq hx hy hx₁ hy₁ u⁻¹ (by
    intro γ
    rw [h₀, map_inv, ← mul_inv, mul_inv_cancel_right]) (by rw [h₁, map_inv, mul_inv_cancel_right])
  let T := restrict ι F.full
  have hb : T.boundary (u⁻¹, 1) = (T.boundary (u, 1))⁻¹ := by
    rw [show (u⁻¹, (1 : B)) = (u, (1 : B))⁻¹ by simp]
    refine Prod.ext (funext fun γ => ?_) (map_inv _ _)
    exact (congrArg ((u, (1 : B))⁻¹⁻¹ * ·) (map_inv (T.act₀ γ) (u, 1))).trans (mul_inv _ _).symm
  rw [he, hb, inv_mul_cancel_right]

end Transport
end Langlands.Endoscopy.Weighted.TorusEnlargement.Positive
