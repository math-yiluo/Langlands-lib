import Langlands.AlgebraicGeometry.PointTopology.FiniteFieldProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.CommutativeLangProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.LangGroupScheme
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Point counts under finite surjections of groups over finite fields -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Counting

universe u v

section Lang

variable {G : Type u} {H : Type v} [Group G] [Group H]
  (q : G →* H) (F : MulAut G) (T : MulAut H)
  (h : ∀ x, q (F x) = T (q x))

/-- Lifts of fixed points, written using arbitrary lifts and the kernel. -/
def fixedLiftEquiv (hq : Function.Surjective q) :
    {x : G // T (q x) = q x} ≃ q.ker × {y : H // T y = y} := by
  choose s hs using hq
  exact {
    toFun := fun x => (⟨x.1 * (s (q x.1))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hs,
      mul_inv_cancel]⟩, ⟨q x.1, x.2⟩)
    invFun := fun p => ⟨p.1.1 * s p.2.1, by
      rw [map_mul, hs, MonoidHom.mem_ker.mp p.1.2, one_mul, p.2.2]⟩
    left_inv := fun x => Subtype.ext (inv_mul_cancel_right _ _)
    right_inv := fun p => by
      have he : q (p.1.1 * s p.2.1) = p.2.1 := by
        rw [map_mul, hs, MonoidHom.mem_ker.mp p.1.2, one_mul]
      exact Prod.ext (Subtype.ext (by dsimp; rw [he, mul_inv_cancel_right])) (Subtype.ext he) }

include h in
/-- The same lifts, written using the Lang value and a fixed point upstairs. -/
def langLiftEquiv (hl : Function.Surjective (fun x : G => x * (F x)⁻¹)) :
    {x : G // T (q x) = q x} ≃ q.ker × {y : G // F y = y} := by
  choose r hr using hl
  have fix (x : G) : F ((r (x * (F x)⁻¹))⁻¹ * x) = (r (x * (F x)⁻¹))⁻¹ * x := by
    let z := r (x * (F x)⁻¹)
    have hz : z * (F z)⁻¹ = x * (F x)⁻¹ := hr _
    rw [map_mul, map_inv]
    change (F z)⁻¹ * F x = z⁻¹ * x
    rw [← eq_inv_mul_iff_mul_eq] at hz
    rw [hz, mul_assoc, inv_mul_cancel_right]
  exact {
    toFun := fun x => (⟨x.1 * (F x.1)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, x.2, mul_inv_cancel]⟩, ⟨_, fix x.1⟩)
    invFun := fun p => ⟨r p.1.1 * p.2.1, by
      have he := congrArg q (hr p.1.1)
      dsimp only at he
      rw [map_mul, map_inv, h, MonoidHom.mem_ker.mp p.1.2, mul_inv_eq_one] at he
      rw [← h, map_mul F, p.2.2, map_mul q, map_mul q, h, ← he]⟩
    left_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _)
    right_inv := fun p => by
      have he : r p.1.1 * p.2.1 * (F (r p.1.1 * p.2.1))⁻¹ = p.1.1 := by
        rw [map_mul, p.2.2, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
        exact hr _
      exact Prod.ext (Subtype.ext he) (Subtype.ext (by dsimp; rw [he, inv_mul_cancel_left])) }

include h in
/-- Equivariant surjections with finite kernel preserve fixed point counts
when the Lang map on the source is surjective. -/
theorem card_fixed_of_lang [Finite q.ker] (hq : Function.Surjective q)
    (hl : Function.Surjective (fun x : G => x * (F x)⁻¹)) :
    Nat.card {x : G // F x = x} = Nat.card {y : H // T y = y} := by
  have e := Nat.card_congr ((langLiftEquiv q F T h hl).symm.trans (fixedLiftEquiv q T hq))
  rw [Nat.card_prod, Nat.card_prod] at e
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos e

end Lang

open GaloisPoint

section Field

variable (k : Type u) [Field k] [Finite k]
  (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "Ω" => AlgebraicClosure k
local notation "A" => CommAlgCat.of k Ω

set_option backward.isDefEq.respectTransparency false in
/-- Galois descent in the point group convention. -/
def fixedPointEquiv : rationalPoints G ≃
    {x : G.affinePoints A // geometricFrobeniusOnPoints k G x = x} := by
  let σ := FiniteField.geometricFrobenius k Ω
  let i := Algebra.ofId k Ω
  let e := RingPoint.changeRing (X := G.X) i
  have h (x : RingPoint k G.X Ω) : geometricFrobeniusOnPoints k G x = x ↔
      ∃! y : RingPoint k G.X k, e y = x := (finiteFieldPoint k G.X).1 x
  have he (y : RingPoint k G.X k) : geometricFrobeniusOnPoints k G (e y) = e y := by
    change ringTestMap k σ.toAlgHom ≫ ringTestMap k i ≫ y = ringTestMap k i ≫ y
    rw [← Category.assoc, ← ringTestMap_comp,
      show σ.toAlgHom.comp i = i by ext]
  refine (rationalPointEquiv k G.X).trans (Equiv.ofBijective (fun y => ⟨e y, he y⟩) ⟨?_, ?_⟩)
  · intro a b hab
    exact ((h (e b)).mp (he b)).unique (congrArg Subtype.val hab) rfl
  · intro x
    obtain ⟨y, hy, -⟩ := (h x.1).mp x.2
    exact ⟨y, Subtype.ext hy⟩

variable {G} {H : GroupScheme (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
/-- A finite surjective homomorphism preserves rational point counts if the
geometric Lang map on its source is surjective. -/
theorem card_rationalPoints_of_lang (q : G ⟶ H) [IsFinite q.hom.hom.left]
    [Surjective q.hom.hom.left]
    (hl : Function.Surjective (fun x : G.affinePoints A =>
      x * (geometricFrobeniusOnPoints k G x)⁻¹)) :
    Nat.card (rationalPoints G) = Nat.card (rationalPoints H) := by
  let f := G.affinePointsTarget q A
  have : IsFinite (kernel q).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme q) inferInstance
  have : Finite (RingPoint k (kernel q).X Ω) := finite_ringPoint_of_isFinite k _ _
  have : Finite f.ker := Finite.of_equiv (RingPoint k (kernel q).X Ω)
    (kernelPointsEquiv q (ringTest k Ω)).toEquiv
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective
      q.hom.hom.left x.left
    exact ⟨Over.homMk y (by rw [← Over.w x, ← hy, Category.assoc, Over.w]),
      Over.OverMorphism.ext hy⟩
  rw [Nat.card_congr (fixedPointEquiv k G), Nat.card_congr (fixedPointEquiv k H)]
  exact card_fixed_of_lang f _ _ (fun x => Category.assoc
    (ringTestMap k (FiniteField.geometricFrobenius k Ω).toAlgHom) x q.hom.hom) hf hl

/-- Connected commutative groups of finite type, including abelian varieties. -/
theorem card_rationalPoints_of_commutative {C : CommGroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType C.X.hom] [QuasiCompact C.X.hom] [ConnectedSpace C.X.left]
    (q : C.toGrp ⟶ H) [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] :
    Nat.card (rationalPoints C.toGrp) = Nat.card (rationalPoints H) :=
  card_rationalPoints_of_lang k q (commutativeLang k C)

set_option backward.isDefEq.respectTransparency false in
/-- Smooth connected affine source, without a commutativity assumption. -/
theorem card_rationalPoints_of_smooth [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace G.X.left] (q : G ⟶ H) [IsFinite q.hom.hom.left]
    [Surjective q.hom.hom.left] :
    Nat.card (rationalPoints G) = Nat.card (rationalPoints H) := by
  let := Fintype.ofFinite k
  let σ := FiniteField.geometricFrobenius k Ω
  let a := FiniteField.frobeniusAlgHom k Ω
  have hσ : σ.toAlgHom.comp a = AlgHom.id k Ω := by
    ext z
    change σ (z ^ Fintype.card k) = z
    rw [map_pow, ← Nat.card_eq_fintype_card]
    exact FiniteField.geometricFrobenius_pow_card k Ω z
  apply card_rationalPoints_of_lang k q
  intro x
  obtain ⟨y, hy⟩ := FiniteFieldTorsorPoint.exists_eq_inv_mul_frobenius G Ω x⁻¹
  let z : G.affinePoints A := ringTestMap k a ≫ y
  have hz : geometricFrobeniusOnPoints k G z = y := by
    change ringTestMap k σ.toAlgHom ≫ ringTestMap k a ≫ y = y
    rw [← Category.assoc, ← ringTestMap_comp, hσ, ringTestMap_id, Category.id_comp]
  refine ⟨z⁻¹, ?_⟩
  change z⁻¹ * (geometricFrobeniusOnPoints k G z⁻¹)⁻¹ = x
  rw [map_inv, hz, inv_inv]
  let w : G.affinePoints A := y
  change x⁻¹ = w⁻¹ * z at hy
  change z⁻¹ * w = x
  simpa only [inv_inv, mul_inv_rev] using congrArg Inv.inv hy.symm

end Field

end Langlands.Ngo.Counting
