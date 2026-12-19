import Langlands.Ngo.Counting.IsogenyCount

/-! # Point counts for quotients with connected commutative kernel -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Counting

universe u v w

section Fixed

variable {K : Type u} {G : Type v} {H : Type w} [Group K] [Group G] [Group H]
    (q : G →* H) (e : K ≃* q.ker) (U : MulAut K) (F : MulAut G) (T : MulAut H)
    (he : ∀ z, (e (U z)).val = F (e z).val) (hq : ∀ x, q (F x) = T (q x))
    (hs : Function.Surjective q) (hl : Function.Surjective (fun z : K => z * (U z)⁻¹))

include he hq hs hl in
/-- Correct an arbitrary lift by a kernel element to obtain a fixed lift. -/
theorem exists_fixed_lift (y : H) (hy : T y = y) : ∃ x, F x = x ∧ q x = y := by
  obtain ⟨x, rfl⟩ := hs y
  have h : x * (F x)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hq, hy, mul_inv_cancel]
  obtain ⟨z, hz⟩ := e.surjective ⟨_, h⟩
  obtain ⟨w, hw⟩ := hl z
  change w * (U w)⁻¹ = z at hw
  rw [← hw, map_mul, map_inv] at hz
  have h' : (e w).val * (e (U w)).val⁻¹ = x * (F x)⁻¹ := congrArg Subtype.val hz
  rw [he, ← eq_inv_mul_iff_mul_eq] at h'
  refine ⟨(e w).val⁻¹ * x, ?_, ?_⟩
  · rw [map_mul, map_inv, h', mul_assoc, inv_mul_cancel_right]
  · rw [map_mul, map_inv, MonoidHom.mem_ker.mp (e w).property, inv_one, one_mul]

/-- Choosing fixed lifts identifies the fixed point set with a product of the
fixed kernel and the fixed quotient, without requiring a homomorphic section. -/
def fixedExactEquiv (he : ∀ z, (e (U z)).val = F (e z).val) (hq : ∀ x, q (F x) = T (q x))
    (hs : Function.Surjective q) (hl : Function.Surjective (fun z : K => z * (U z)⁻¹)) :
    {x : G // F x = x} ≃ {z : K // U z = z} × {y : H // T y = y} := by
  choose s sf sq using fun y : {y : H // T y = y} => exists_fixed_lift q e U F T he hq hs hl y.1 y.2
  let f : {z : K // U z = z} × {y : H // T y = y} → {x : G // F x = x} :=
    fun p => ⟨(e p.1.val).val * s p.2, by rw [map_mul, ← he, p.1.property, sf]⟩
  have fq (p) : q (f p).val = p.2.val := by
    change q ((e p.1.val).val * s p.2) = _
    rw [map_mul, MonoidHom.mem_ker.mp (e p.1.val).property, one_mul, sq]
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨z, y⟩ ⟨w, t⟩ h
    have hyt : y = t := Subtype.ext
      ((fq (z, y)).symm.trans ((congrArg (fun x => q x.val) h).trans (fq (w, t))))
    subst t
    exact Prod.ext (Subtype.ext (e.injective (Subtype.ext
      (mul_right_cancel (congrArg Subtype.val h))))) rfl
  · rintro ⟨x, hx⟩
    let y : {y : H // T y = y} := ⟨q x, by rw [← hq, hx]⟩
    have h : x * (s y)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, sq, show y.val = q x from rfl, mul_inv_cancel]
    obtain ⟨z, hz⟩ := e.surjective ⟨_, h⟩
    have hz' : (e z).val = x * (s y)⁻¹ := congrArg Subtype.val hz
    have hu : U z = z := by
      apply e.injective
      apply Subtype.ext
      rw [he, hz', map_mul, map_inv, hx, sf]
    exact ⟨(⟨z, hu⟩, y), Subtype.ext (show (e z).val * s y = x by rw [hz', inv_mul_cancel_right])⟩

end Fixed

open GaloisPoint

variable (k : Type u) [Field k] [Finite k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

local notation "Ω" => AlgebraicClosure k
local notation "A" => CommAlgCat.of k Ω

set_option backward.isDefEq.respectTransparency false in
/-- A surjection locally of finite type with connected commutative kernel of
finite type induces a product formula for the rational point counts. -/
theorem card_rationalPoints_of_exact (q : G ⟶ H) [LocallyOfFiniteType q.hom.hom.left]
    [Surjective q.hom.hom.left] [LocallyOfFiniteType (kernel q).X.hom]
    [QuasiCompact (kernel q).X.hom] [ConnectedSpace (kernel q).X.left]
    [IsCommMonObj (kernel q).X] :
    Nat.card (rationalPoints G) = Nat.card (rationalPoints (kernel q)) * Nat.card (rationalPoints H) := by
  let f := G.affinePointsTarget q A
  let e : affinePoints (kernel q) A ≃* f.ker := kernelPointsEquiv q (ringTest k Ω)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective
      q.hom.hom.left x.left
    exact ⟨Over.homMk y (by rw [← Over.w x, ← hy, Category.assoc, Over.w]),
      Over.OverMorphism.ext hy⟩
  let r := ringTestMap k (FiniteField.geometricFrobenius k Ω).toAlgHom
  rw [Nat.card_congr (fixedPointEquiv k G), Nat.card_congr (fixedPointEquiv k (kernel q)),
    Nat.card_congr (fixedPointEquiv k H), ← Nat.card_prod]
  exact Nat.card_congr (fixedExactEquiv f e _ _ _
    (fun z => Category.assoc r z (kernelι q).hom.hom)
    (fun x => Category.assoc r x q.hom.hom) hf (commutativeLang k { toGrp := kernel q }))

end Langlands.Ngo.Counting
