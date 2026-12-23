import Langlands.Endoscopy.Weighted.RootOrientation

/-! # Positive coordinates for simultaneous enlargements -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.TorusEnlargement
open Principal WeylCup

variable {G U V A B K I J : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup A]
  [CommGroup B] [CommGroup K] {C : TorusComplex G U V}
  (E : TorusEnlargement C A) (F : TorusEnlargement C B)

/-- Adjoin two independent families of auxiliary coordinates at once. -/
def combine : TorusEnlargement C (A × B) where
  act :=
    { toFun g := (E.act g).prodCongr (F.act g)
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := by intro g h; rw [map_mul, map_mul]; rfl }
  left g := ((E.left g).comp (MonoidHom.fst A B)) * ((F.left g).comp (MonoidHom.snd A B))
  right g := (E.right g).prod (F.right g)
  left_one := by intro x; exact (congrArg₂ (· * ·) (E.left_one x.1) (F.left_one x.2)).trans (one_mul _)
  right_one v := Prod.ext (E.right_one v) (F.right_one v)
  left_mul g h x := by
    change E.left (g * h) x.1 * F.left (g * h) x.2 = C.act₀ g (E.left h x.1 * F.left h x.2) *
      (E.left g (E.act h x.1) * F.left g (F.act h x.2))
    rw [E.left_mul, F.left_mul, map_mul, mul_mul_mul_comm]
  right_mul g h v := Prod.ext (E.right_mul g h v) (F.right_mul g h v)
  killed g x := by
    change C.d (E.left g x.1 * F.left g x.2) = 1
    rw [map_mul, E.killed, F.killed, mul_one]
  kills g u := Prod.ext (E.kills g u) (F.kills g u)
  regular f := E.regular (fun g => ((f g).1, (f g).2.1)) ∧ F.regular (fun g => ((f g).1, (f g).2.2))
  reg f h := ⟨E.reg f h, F.reg f h⟩

/-- The action on pairs, the inversion product and the inverted root evaluations,
expressed on the positive representatives. -/
structure Positive (a : G →* MulAut K) (I : Type*) [Fintype I] where
  equiv : A ≃* (I → K)
  back : G → I → I
  neg : G → I → Bool
  coroot : I → K →* U
  root : I → V →* K
  act : ∀ g x i, equiv (E.act g x) i = a g (equiv x (back g i))
  left : ∀ g x, E.left g x = (∏ i, if neg g i then coroot i (equiv (E.act g x) i) else 1)⁻¹
  right : ∀ g v i, equiv (E.right g v) i = if neg g i then (root i (C.act₁ g v))⁻¹ else 1

variable {E F} {a : G →* MulAut K} [Fintype I] [Fintype J]
  (e : E.Positive a I) (f : F.Positive a J)

namespace Positive

def sumEquiv : A × B ≃* (I ⊕ J → K) where
  toFun x := Sum.elim (e.equiv x.1) (f.equiv x.2)
  invFun t := (e.equiv.symm (t ∘ Sum.inl), f.equiv.symm (t ∘ Sum.inr))
  left_inv x := Prod.ext (e.equiv.symm_apply_apply x.1) (f.equiv.symm_apply_apply x.2)
  right_inv t := by
    funext i
    cases i with
    | inl i => exact congrFun (e.equiv.apply_symm_apply (t ∘ Sum.inl)) i
    | inr i => exact congrFun (f.equiv.apply_symm_apply (t ∘ Sum.inr)) i
  map_mul' x y := by funext i; cases i <;> simp [map_mul]

/-- The positive representatives in the two families form a disjoint union. -/
def sum : (E.combine F).Positive a (I ⊕ J) where
  equiv := e.sumEquiv f
  back g := Sum.map (e.back g) (f.back g)
  neg g := Sum.elim (e.neg g) (f.neg g)
  coroot := Sum.elim e.coroot f.coroot
  root := Sum.elim e.root f.root
  act g x i := by
    cases i with
    | inl i => exact e.act g x.1 i
    | inr i => exact f.act g x.2 i
  left g x := by
    change E.left g x.1 * F.left g x.2 = _
    rw [e.left, f.left, Fintype.prod_sum_type, mul_inv]
    rfl
  right g v i := by
    cases i with
    | inl i => exact e.right g v i
    | inr i => exact f.right g v i

end Positive

variable {s : RootSigns G I} (r : s.Coordinates a C) (P : (G → I → K) → Prop) (hP : P 1)

/-- Signed coordinates are already indexed by positive roots. -/
def ofSigns : (r.enlarge P hP).Positive a I where
  equiv := MulEquiv.refl _
  back g := s.back g
  neg := s.neg
  coroot := r.coroot
  root := r.root
  act _ _ _ := rfl
  left _ _ := rfl
  right _ _ _ := rfl

section
variable (E) {L Γ : Type*} [Group Γ] (π : Γ →* G) {o : RootOrientation G L}
  [Fintype o.pos] (t : o.Evaluation a C) (D : (G → o.pos → K) → Prop) (hD : D 1)

private theorem act₀_assoc (g : G) (x : (U × A) × (o.pos → K)) :
    MulEquiv.prodAssoc
      (((t.onFull E).coordinates.enlarge D hD).act₀ g x) =
    (E.combine (t.coordinates.enlarge D hD)).act₀ g (MulEquiv.prodAssoc x) := by
  have hl : (t.onFull E).coordinates.left g x.2 = (t.coordinates.left g x.2, 1) := by
    simp only [RootSigns.Coordinates.left, MonoidHom.inv_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, t.inversion_onFull, Prod.inv_mk, inv_one]
  change MulEquiv.prodAssoc ((C.act₀ g x.1.1 * E.left g x.1.2, E.act g x.1.2) *
    (t.onFull E).coordinates.left g x.2, o.signs.act a g x.2) = _
  rw [hl]
  exact Prod.ext (mul_assoc _ _ _) (Prod.ext (mul_one _) rfl)

/-- After restriction, reassociate the iterated enlargement into a simultaneous one. -/
def associate : (restrict π ((t.onFull E).coordinates.enlarge D hD).full).Map
    (restrict π (E.combine (t.coordinates.enlarge D hD)).full) where
  f₀ := MulEquiv.prodAssoc.toMonoidHom
  f₁ := MulEquiv.prodAssoc.toMonoidHom
  eq₀ g := act₀_assoc E t D hD (π g)
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ _ := trivial

/-- Inverse reassociation, for the contravariant map on parameters. -/
def unassociate : (restrict π (E.combine (t.coordinates.enlarge D hD)).full).Map
    (restrict π ((t.onFull E).coordinates.enlarge D hD).full) where
  f₀ := MulEquiv.prodAssoc.symm.toMonoidHom
  f₁ := MulEquiv.prodAssoc.symm.toMonoidHom
  eq₀ g x := by
    apply MulEquiv.prodAssoc.injective
    exact (act₀_assoc E t D hD (π g) (MulEquiv.prodAssoc.symm x)).symm
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ _ := trivial
end

end Langlands.Endoscopy.Weighted.TorusEnlargement
