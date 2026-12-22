import Langlands.Stabilization.Geometric.Descent.StableLifts
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Rational automorphisms representing stable components -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPoint
open TwistedElliptic (Geom Gal geometricPoint)

variable {F : Type u} [Field F] [CharZero F]
    {G Q H : GroupScheme (Spec (CommRingCat.of F))} {hQ : IsConnectedReductive Q}
    {x : rationalPoints Q} {q : G ⟶ Q} {i : H ⟶ G}

theorem stableLifts.discrepancy (a : stableLifts hQ x q) (σ : Gal F) :
    a.val.2 * (conjugate F (AlgebraicClosure F) G σ a.val.2)⁻¹ ∈
      (geomMap (descendantι hQ x q)).range := by
  have mem : (a.val.1, conjugate F (AlgebraicClosure F) G σ a.val.2) ∈ stableLifts hQ x q := by
    obtain ⟨b, hb, hb'⟩ := a.property
    refine ⟨conjugate F (AlgebraicClosure F) _ σ b, ?_, ?_⟩
    · exact (geomMap_conjugate _ σ b).trans ((congrArg (conjugate F (AlgebraicClosure F) Q σ) hb).trans
        (geomMap_conjugate q σ a.val.2).symm)
    · rw [geomMap_conjugate, hb', conjugate_geometricPoint]
  let t : stableLifts hQ x q := ⟨_, mem⟩
  apply (mem_ker_stableLiftProjection hQ x q (a * t⁻¹)).mp
  exact MonoidHom.mem_ker.mpr (mul_inv_cancel a.val.1)

/-- The rational automorphism `e` becomes conjugation by a geometric lift of
`c` after extension of scalars. The inclusion of the descendant is `i`. -/
def RealizesComponent (hQ : IsConnectedReductive Q) (x : rationalPoints Q)
    (q : G ⟶ Q) (i : H ⟶ G) (c : StableComponents hQ x) (e : H ≅ H) : Prop :=
  ∃ g : Geom G, (c, g) ∈ stableLifts hQ x q ∧ ∀ y : Geom H,
    geomMap i (geomMap e.hom y) = g * geomMap i y * g⁻¹

/-- Innerness over the algebraic closure allows the conjugator to lack a
rational representative. -/
def GeometricallyInner (e : H ≅ H) : Prop :=
  ∃ z : Geom H, ∀ y, geomMap e.hom y = z * y * z⁻¹

omit [CharZero F] in
private theorem geomMap_comp_apply {A B D : GroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ B) (g : B ⟶ D) (z : Geom A) :
    geomMap (f ≫ g) z = geomMap g (geomMap f z) := by
  simp only [geomMap, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

namespace RealizesComponent

variable {a b : StableComponents hQ x} {e f : H ≅ H}

theorem refl : RealizesComponent hQ x q i 1 (Iso.refl H) := by
  refine ⟨1, (stableLifts hQ x q).one_mem, fun y => ?_⟩
  simp [geomMap]

set_option maxHeartbeats 500000 in
theorem mul (he : RealizesComponent hQ x q i a e) (hf : RealizesComponent hQ x q i b f) :
    RealizesComponent hQ x q i (a * b) (f ≪≫ e) := by
  obtain ⟨u, hu, ue⟩ := he
  obtain ⟨v, hv, vf⟩ := hf
  have hm := (stableLifts hQ x q).mul_mem hu hv
  refine ⟨u * v, hm, fun y => ?_⟩
  rw [Iso.trans_hom, geomMap_comp_apply, ue, vf]
  simp only [mul_inv_rev, mul_assoc]

set_option maxHeartbeats 500000 in
theorem inv (he : RealizesComponent hQ x q i a e) :
    RealizesComponent hQ x q i a⁻¹ e.symm := by
  obtain ⟨u, hu, ue⟩ := he
  have hm := (stableLifts hQ x q).inv_mem hu
  refine ⟨u⁻¹, hm, fun y => ?_⟩
  have hh := ue (geomMap e.inv y)
  rw [← geomMap_comp_apply e.inv e.hom, e.inv_hom_id] at hh
  have hid : geomMap (𝟙 H) y = y := by simp [geomMap]
  rw [hid] at hh
  rw [Iso.symm_hom, hh]
  rw [inv_inv, ← mul_assoc u⁻¹ (u * _), inv_mul_cancel_left, inv_mul_cancel_right]

theorem inner (hi : (SubgroupFunctor.range (descendantι hQ x q)).IsRepresentedBy i)
    (he : RealizesComponent hQ x q i 1 e) : GeometricallyInner e := by
  obtain ⟨u, hu, ue⟩ := he
  have h := (mem_ker_stableLiftProjection hQ x q ⟨(1, u), hu⟩).mp rfl
  change u ∈ (SubgroupFunctor.range (descendantι hQ x q)).carrier _ at h
  rw [← hi.2] at h
  obtain ⟨z, rfl⟩ := show u ∈ (geomMap i).range from h
  refine ⟨z, fun y => ?_⟩
  let := hi.1
  apply (cancel_mono i.hom.hom).mp
  change geomMap i (geomMap e.hom y) = geomMap i (z * y * z⁻¹)
  rw [ue, map_mul, map_mul, map_inv]

end RealizesComponent

/-- Rational realization of the geometric component action for a quasi-split
descendant, over any characteristic zero field. -/
def StableAutomorphismStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (Z : CommGroupScheme (Spec (CommRingCat.of K)))
    (A B D : GroupScheme (Spec (CommRingCat.of K))) (j : Z.toGrp ⟶ A) (p : A ⟶ B)
    (h : CentralQuotient j p) (s : rationalPoints B) (k : D ⟶ A),
    (SubgroupFunctor.range (descendantι h.target s p)).IsRepresentedBy k →
    IsConnectedReductive D → IsQuasiSplit D → ∀ c : StableComponents h.target s,
    ∃ e : D ≅ D, RealizesComponent h.target s p k c e

end Langlands.Stabilization.Geometric.Descent
