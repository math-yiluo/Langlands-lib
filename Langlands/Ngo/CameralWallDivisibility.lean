import Langlands.Ngo.CameralComparison
import Langlands.Ngo.CameralWallTranslation

/-! # Root congruences over arbitrary tests -/

noncomputable section
universe u v z
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {ι : Type v} {X : Type u} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {A : Test k P}
    {B : Type u} [CommRing B]

private lemma unit_of_geometric {a : B}
    (ha : ∀ (L : Type u) [Field L] [IsAlgClosed L] (y : B →+* L), y a ≠ 0) :
    IsUnit a := by
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let L := AlgebraicClosure (B ⧸ m)
  apply ha L ((algebraMap (B ⧸ m) L).comp (Ideal.Quotient.mk m))
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hle
    (Ideal.mem_span_singleton.mpr (dvd_refl a))), map_zero]

set_option synthInstance.maxHeartbeats 120000 in
/-- The reflection acts trivially after killing the root form, over any ring. -/
private lemma reflect (y : coverRing k P A →+* B) (i : ι)
    (hy : y (toralLinear k (P.root i) ⊗ₜ[toralInvariants k P] (1 : A)) = 0) :
    ∀ t, y (FixedWeil.act (toralInvariantAction k P) A
      (RootPairing.weylGroup.ofIdx P i) t) = y t := by
  let w := RootPairing.weylGroup.ofIdx P i
  let u : toralAlgebra k X →+* B := y.comp Algebra.TensorProduct.includeLeftRingHom
  let : Algebra k B := (u.comp (algebraMap k (toralAlgebra k X))).toAlgebra
  let q : toralAlgebra k X →ₐ[k] B := { u with commutes' := fun _ => rfl }
  have he : q.comp (toralAction k P w) = q := by
    apply toralAlgHom_ext
    intro a
    rw [AlgHom.comp_apply, toralAction_linear]
    change q (toralLinearMap k X (P.reflection i a)) = q (toralLinearMap k X a)
    rw [RootPairing.reflection_apply, map_sub, map_zsmul, map_sub, map_zsmul,
      show q (toralLinearMap k X (P.root i)) = 0 from hy, smul_zero, sub_zero]
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul a c =>
    have hm (b : toralAlgebra k X) :
        y (b ⊗ₜ[toralInvariants k P] c) =
          q b * y ((1 : toralAlgebra k X) ⊗ₜ[toralInvariants k P] c) := by
      change _ = y (b ⊗ₜ[toralInvariants k P] (1 : A)) * _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change y (toralAction k P w a ⊗ₜ[toralInvariants k P] c) = _
    rw [hm, hm a, ← AlgHom.comp_apply, he]

open Multiplicative

private lemma sq_one (a : fixedPoints k P A) (y : coverRing k P A →+* B) (i : ι)
    (hy : y (toralLinear k (P.root i) ⊗ₜ[toralInvariants k P] (1 : A)) = 0) :
    y (a.val (.ofAdd (P.root i))) ^ 2 = 1 := by
  let w := RootPairing.weylGroup.ofIdx P i
  have h := a.property w (P.root i)
  change a.val (.ofAdd (P.reflection i (P.root i))) = _ at h
  rw [P.reflection_apply_self, ofAdd_neg, map_inv a.val] at h
  let t := a.val (.ofAdd (P.root i))
  have he : y (↑t⁻¹ : coverRing k P A) = y (t : coverRing k P A) := by
    rw [show t⁻¹ = _ from h]
    exact reflect y i hy _
  have hm := congrArg y t.inv_mul
  rw [map_mul, he, map_one] at hm
  rw [sq]
  exact hm

variable [Finite ι] {b : P.Base}

theorem eq_one (hg : GoodCharacteristic k b) {a : fixedPoints k P A}
    (ha : a ∈ rootPoints k P A) (y : coverRing k P A →+* B) (i : ι)
    (hy : y (toralLinear k (P.root i) ⊗ₜ[toralInvariants k P] (1 : A)) = 0) :
    y (a.val (.ofAdd (P.root i))) = 1 := by
  let t : B := y (a.val (.ofAdd (P.root i)))
  have hu : IsUnit (t + 1) := by
    apply unit_of_geometric
    intro L _ _ f
    have hr : ReflectionFixed (f.comp y) i := by
      intro z
      exact congrArg f (reflect y i hy z)
    have hn : f t ≠ -1 := (mem_rootPoints_iff hg a).mp ha L (f.comp y) i hr
    rw [map_add, map_one]
    exact fun h => hn (eq_neg_iff_add_eq_zero.mpr h)
  have ht : t ^ 2 = 1 := sq_one a y i hy
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  change (t + 1) * (t - 1) = _
  rw [← sq_sub_sq, ht, one_pow, sub_self, mul_zero]

theorem dvd (hg : GoodCharacteristic k b) {a : fixedPoints k P A}
    (ha : a ∈ rootPoints k P A) (y : coverRing k P A →+* B) (i : ι) :
    y (toralLinear k (P.root i) ⊗ₜ[toralInvariants k P] (1 : A)) ∣
      y (a.val (.ofAdd (P.root i))) - 1 := by
  let r := y (toralLinear k (P.root i) ⊗ₜ[toralInvariants k P] (1 : A))
  let q := Ideal.Quotient.mk (Ideal.span {r})
  have hr : q r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl r))
  have h := eq_one hg ha (q.comp y) i hr
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_one, sub_eq_zero]
  exact h

section Torus
open SplitCharacterPoint

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) [Algebra k B]

/-- Evaluate an equivariant map at a lift to the toral cover. -/
theorem exists_torus (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] B)
    (a : fixedPoints k p.rootDatum (testAt p.rootDatum x)) :
    ∃ t : Lie.AffinePoints p.torus.toGrp B, ∀ χ : characterLattice p.torus,
      (value χ t : B) = evaluation p.rootDatum x (a.val (.ofAdd χ)) := by
  let z := (Units.map (evaluation p.rootDatum x).toMonoidHom).comp a.val
  let f := AddMonoidAlgebra.lift k B (characterLattice p.torus) ((Units.coeHom B).comp z)
  refine ⟨Lie.affineMap p.torus.toGrp f (universalPoint p.isSplitTorus), fun χ => ?_⟩
  rw [value_affineMap, value_universalPoint, monomialUnit_val]
  change f (AddMonoidAlgebra.single χ 1) = (z (.ofAdd χ) : B)
  simp [f]

theorem exists_parameter (hg : GoodCharacteristic k p.base)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] B}
    {a : fixedPoints k p.rootDatum (testAt p.rootDatum x)}
    (ha : a ∈ rootPoints k p.rootDatum (testAt p.rootDatum x))
    {t : Lie.AffinePoints p.torus.toGrp B}
    (ht : ∀ χ : characterLattice p.torus,
      (value χ t : B) = evaluation p.rootDatum x (a.val (.ofAdd χ))) (i : p.rootIndex) :
    ∃ q : B, (Lie.characterValue (p.rootDatum.root i) t : B) - 1 =
      x (toralLinear k (p.rootDatum.root i)) * q := by
  change x (toralLinear k (p.rootDatum.root i)) ∣ (value (p.rootDatum.root i) t : B) - 1
  rw [ht]
  have h := dvd hg ha (evaluation p.rootDatum x) i
  let := (x.comp (toralInvariants k p.rootDatum).val).toRingHom.toAlgebra
  rw [evaluation_tmul, mul_one] at h
  exact h

end Torus

section Extension
open LocalSplitCell
open scoped CategoryTheory.MonObj

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) [Algebra k B] {C : Type u} [CommRing C] [Algebra k C]

/-- The parameter extending the conjugated torus point is the quotient of
the root value minus one by the root linear form. -/
theorem extend_conj {α : characterLattice p.torus} {xp : Ga k ⟶ G}
    (hp : VectorGroup.IsTorusEquivariant p.inclusion xp α)
    {t : Lie.AffinePoints p.torus.toGrp B} {d q : B}
    (hq : (Lie.characterValue α t : B) - 1 = d * q) (f : B →ₐ[k] C) {c : C}
    (hc : f d * c = -1) :
    Lie.affineMap G f (point xp q * (t ≫ p.inclusion.hom.hom)) =
      point xp c * (Lie.affineMap p.torus.toGrp f t ≫ p.inclusion.hom.hom) * (point xp c)⁻¹ := by
  rw [conj_torus p hp, map_mul, map_point]
  have ht : (Lie.characterValue α (Lie.affineMap p.torus.toGrp f t) : C) =
      f (Lie.characterValue α t) := SplitCharacterPoint.value_affineMap f α t
  have he : c - f (Lie.characterValue α t) * c = f q := by
    have h := congrArg f hq
    rw [map_sub, map_one, map_mul] at h
    calc
      _ = -((f (Lie.characterValue α t) - 1) * c) := by ring
      _ = f q := by rw [h, mul_right_comm, hc, neg_one_mul, neg_neg]
  rw [ht, he, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

end Extension
end Langlands.Ngo.Cameral.Wall
