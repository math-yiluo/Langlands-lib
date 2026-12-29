import Langlands.Endoscopy.GeometricTransfer.KColumnRestriction
import Langlands.Endoscopy.GeometricTransfer.KEnclosingDifference
import Mathlib.Algebra.Module.Projective

/-! # Character pushout for the auxiliary fibre product -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference
open SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
variable {A B M H : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] [CommGroup H] {D : Coordinates conjugation A B}
  {P : Presentation D M} (X : P.Difference)

theorem exists_splitting [Module.Free ℤ (Additive P.r.ker)] :
    ∃ l : P.r.ker →* M, ∀ n, X.q (l n) = n := by
  let q := X.q.toAdditive.toIntLinearMap
  obtain ⟨l, hl⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr X.onto)
  exact ⟨l.toAddMonoidHom.toMultiplicative, fun n =>
    DFunLike.congr_fun hl (Additive.ofMul n)⟩

/-- Pullback to the auxiliary torus of characters of the norm torus,
together with an integral splitting used to write the character pushout. -/
structure Fiber (X : P.Difference) (H : Type) [CommGroup H] where
  aux : Characters H
  i : X.q.ker →* H
  equivariant : ∀ x y : X.q.ker, P.source.τ x.val = y.val → aux.τ (i x) = i y
  l : P.r.ker →* M
  splitting : ∀ n, X.q (l n) = n

namespace Fiber
variable {X} (T : X.Fiber H)

/-- Remove the chosen lift of the quotient coordinate. -/
def remainder : M →* X.q.ker := (MonoidHom.id M / T.l.comp X.q).codRestrict X.q.ker (by
  intro m
  change X.q (m / T.l (X.q m)) = 1
  rw [map_div, T.splitting, div_eq_one])

/-- Pullback of characters along the projection to the source torus. -/
def source : M →* H × P.r.ker := (T.i.comp T.remainder).prod X.q

theorem source_ker (x : X.q.ker) : T.source x.val = (T.i x, 1) := by
  have he : X.q x.val = 1 := x.property
  have hr : T.remainder x.val = x := by
    apply Subtype.ext
    change x.val / T.l (X.q x.val) = x.val
    rw [he, map_one, div_one]
  exact Prod.ext (congrArg T.i hr) he

theorem source_lift (n : P.r.ker) : T.source (T.l n) = (1, n) := by
  have hr : T.remainder (T.l n) = 1 := by
    apply Subtype.ext
    change T.l n / T.l (X.q (T.l n)) = 1
    rw [T.splitting, div_eq_one]
  exact Prod.ext ((congrArg T.i hr).trans (map_one T.i)) (T.splitting n)

variable {V : Type} [CommGroup V]

/-- Descent of compatible character maps out of the two factors. -/
def descend (f : H →* V) (g : M →* V) : H × P.r.ker →* V :=
  (f.comp (MonoidHom.fst _ _)) * ((g.comp T.l).comp (MonoidHom.snd _ _))

theorem descend_aux (f : H →* V) (g : M →* V) (h : H) : T.descend f g (h, 1) = f h := by
  change f h * g (T.l 1) = _
  rw [map_one, map_one, mul_one]

theorem descend_source (f : H →* V) (g : M →* V) (he : ∀ x : X.q.ker, f (T.i x) = g x.val)
    (m : M) : T.descend f g (T.source m) = g m := by
  change f (T.i (T.remainder m)) * g (T.l (X.q m)) = _
  rw [he, ← map_mul]
  exact congrArg g (div_mul_cancel m (T.l (X.q m)))

theorem unique (f : H →* V) (g : M →* V) (b : H × P.r.ker →* V)
    (hf : ∀ h, b (h, 1) = f h) (hg : ∀ m, b (T.source m) = g m) : b = T.descend f g := by
  apply MonoidHom.ext
  rintro ⟨h, n⟩
  change b (h, n) = f h * g (T.l n)
  rw [← hf, ← hg, T.source_lift, ← map_mul]
  simp

/-- The involution induced by those of the two tori. -/
def action : H × P.r.ker →* H × P.r.ker :=
  T.descend ((MonoidHom.inl _ _).comp T.aux.τ) (T.source.comp P.source.τ)

theorem action_aux (h : H) : T.action (h, 1) = (T.aux.τ h, 1) := T.descend_aux _ _ h

theorem action_source (m : M) : T.action (T.source m) = T.source (P.source.τ m) := by
  apply T.descend_source _ _ _ m
  intro x
  let y : X.q.ker := ⟨P.source.τ x.val, by
    change X.q (P.source.τ x.val) = 1
    rw [X.equivariant, show X.q x.val = 1 from x.property, map_one]⟩
  change (T.aux.τ (T.i x), 1) = T.source y.val
  rw [T.equivariant x y rfl, T.source_ker]

theorem action_snd (z : H × P.r.ker) : (T.action z).2 = P.relations.τ z.2 := by
  change 1 * X.q (P.source.τ (T.l z.2)) = _
  rw [one_mul, X.equivariant, T.splitting]

def characters : Characters (H × P.r.ker) where
  τ := T.action
  involutive z := by
    obtain ⟨h, n⟩ := z
    have he : (h, n) = (h, (1 : P.r.ker)) * T.source (T.l n) := by rw [T.source_lift]; simp
    rw [he, map_mul, T.action_aux, T.action_source, map_mul, T.action_aux, T.action_source,
      T.aux.involutive, P.source.involutive]

/-- The map from the source through the quotient into the fibre product. -/
def factor : LiftMap.Factor P (H × P.r.ker) where
  target := T.characters
  q := P.r.ker.subtype.comp (MonoidHom.snd _ _)
  equivariant z := congrArg Subtype.val (T.action_snd z)
  killed z := z.2.property

theorem lattice [Module.Free ℤ (Additive H)] [Module.Finite ℤ (Additive H)]
    [Module.Free ℤ (Additive P.r.ker)] [Module.Finite ℤ (Additive P.r.ker)] :
    Module.Free ℤ (Additive (H × P.r.ker)) ∧ Module.Finite ℤ (Additive (H × P.r.ker)) := by
  let e : Additive (H × P.r.ker) ≃+ Additive H × Additive P.r.ker :=
    { toFun := fun p => (Additive.ofMul p.toMul.1, Additive.ofMul p.toMul.2)
      invFun := fun p => Additive.ofMul (p.1.toMul, p.2.toMul)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨Module.Free.of_equiv e.symm.toIntLinearEquiv, Module.Finite.equiv e.symm.toIntLinearEquiv⟩

end Fiber
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference
