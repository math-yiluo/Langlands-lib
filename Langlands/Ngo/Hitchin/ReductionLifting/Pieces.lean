import Langlands.Ngo.Hitchin.ReductionLifting.Overlap

/-! # Cocycle identities on the two summands of a refinement -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.ReductionLifting.Problem

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U V V' Y Z T B : Over S} {J K : GroupScheme S}
  {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {i : J ⟶ K} {a : U ⟶ Y} {f : V ⟶ U} {g : V' ⟶ U}
  {r : Transition (f ≫ a) J} {r' : Transition (g ≫ a) J} {L : Problem D s i a}

/-- A point landing entirely in one summand. -/
abbrev Piece (V V' Z : Over S) := (Z ⟶ V) ⊕ (Z ⟶ V')

namespace Piece

def pre (t : T ⟶ Z) (u : Piece V V' Z) : Piece V V' T :=
  u.map (t ≫ ·) (t ≫ ·)

def map (f : V ⟶ U) (g : V' ⟶ U) (u : Piece V V' Z) : Z ⟶ U :=
  u.elim (· ≫ f) (· ≫ g)

lemma pre_map (f : V ⟶ U) (g : V' ⟶ U) (t : T ⟶ Z) (u : Piece V V' Z) :
    map f g (pre t u) = t ≫ map f g u := by cases u <;> exact Category.assoc _ _ _

abbrev Same (a : U ⟶ Y) (f : V ⟶ U) (g : V' ⟶ U) (u v : Piece V V' Z) :=
  map f g u ≫ a = map f g v ≫ a

lemma same_pre (t : T ⟶ Z) {u v : Piece V V' Z} (h : Same a f g u v) :
    Same a f g (pre t u) (pre t v) := by
  unfold Same
  rw [pre_map, pre_map, Category.assoc, Category.assoc, h]

lemma uncurry {u : Z ⟶ V} {v : Z ⟶ V'} (h : (u ≫ f) ≫ a = (v ≫ g) ≫ a) :
    u ≫ f ≫ a = v ≫ g ≫ a := by rw [← Category.assoc, ← Category.assoc, h]

end Piece

namespace Bridge
open Piece
variable (x : Bridge L r r')

def mixed : ∀ (u v : Piece V V' Z), Same a f g u v → (Z ⟶ J.X)
  | .inl u, .inl v, h => r.val u v (uncurry h)
  | .inl u, .inr v, h => x.val u v (uncurry h)
  | .inr u, .inl v, h => (x.val v u (uncurry h.symm))⁻¹
  | .inr u, .inr v, h => r'.val u v (uncurry h)

lemma mixed_nat (t : T ⟶ Z) (u v : Piece V V' Z) (h : Same a f g u v) :
    t ≫ x.mixed u v h = x.mixed (pre t u) (pre t v) (same_pre t h) := by
  cases u <;> cases v <;> simp only [pre, Sum.map_inl, Sum.map_inr, mixed, GrpObj.comp_inv]
  · apply r.nat
  · apply x.nat
  · congr 1
    apply x.nat
  · apply r'.nat

variable (hr : L.Solves f r) (hr' : L.Solves g r')
include hr hr'

lemma mixed_fits (u v : Piece V V' Z) (h : Same a f g u v) :
    L.Fits (map f g u) (map f g v) h (x.mixed u v h) := by
  cases u <;> cases v
  · exact hr.fits _ _ (uncurry h) h
  · exact x.fits _ _ (uncurry h)
  · exact Fits.inv L _ _ h.symm _ (x.fits _ _ (uncurry h.symm))
  · exact hr'.fits _ _ (uncurry h) h

lemma mixed_law (u v w : Piece V V' Z) (h : Same a f g u v) (k : Same a f g v w) :
    x.mixed u v h * x.mixed v w k = x.mixed u w (h.trans k) := by
  cases u <;> cases v <;> cases w <;> simp only [mixed]
  · apply hr.law
  · apply x.left
  · apply mul_inv_eq_iff_eq_mul.mpr
    exact (x.left _ _ _ (uncurry (h.trans k)) (uncurry k.symm)).symm
  · apply x.right
  · rw [hr.law.inv r _ _ (uncurry k), ← mul_inv_rev, x.left]
  · apply inv_mul_eq_iff_eq_mul.mpr
    exact (x.right _ _ _ (uncurry h.symm) (uncurry (h.trans k))).symm
  · rw [hr'.law.inv r' _ _ (uncurry h), ← mul_inv_rev, x.right]
  · apply hr'.law

end Bridge
end Langlands.Ngo.Hitchin.ReductionLifting.Problem
