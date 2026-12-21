import Langlands.Stabilization.Geometric.Descent.StableConjugacy
import Langlands.Stabilization.Geometric.Descent.CentralTranslation

/-! # Geometric lifts of rational points of the component scheme -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison GroupScheme.GaloisPoint
open TwistedElliptic (Geom Gal geometricPoint)

variable {F : Type u} [Field F] {G Q : GroupScheme (Spec (CommRingCat.of F))}

namespace Components.Model

variable {H : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (m : Components.Model H)

theorem geomMap_surjective : Function.Surjective (geomMap m.proj) := by
  let L := AlgebraicClosure F
  intro c
  obtain ⟨a, ha⟩ := (m.extend L).comparison_surjective ((baseChangeCoeffEquiv F L m.group).symm c)
  obtain ⟨b, rfl⟩ := rationalComponentProjection_surjective _ a
  refine ⟨baseChangeCoeffEquiv F L H b, ?_⟩
  rw [comparison_projection] at ha
  exact (baseChangeCoeffEquiv_map F L m.proj b).symm.trans
    ((congrArg (baseChangeCoeffEquiv F L m.group) ha).trans (MulEquiv.apply_symm_apply _ _))

theorem geomMap_eq_one (b : Geom H) :
    geomMap m.proj b = 1 ↔ b ∈ (geomMap (identityComponentι H)).range := by
  change b ≫ m.proj.hom.hom = 1 ↔ b ∈ (SubgroupFunctor.range (identityComponentι H)).carrier _
  rw [← mem_range_kernelι_iff, m.quotient.2.2.2]

end Components.Model

variable [CharZero F] (hQ : IsConnectedReductive Q) (x : rationalPoints Q) (q : G ⟶ Q)

local notation "C" => (fullCentralizer hQ x)
local notation "P" => (Components.model (SubgroupFunctor.ClosedRepresentative.group (fullCentralizer hQ x)))

/-- Pairs of a rational component and a geometric point upstairs whose
projection centralizes `x` and belongs to that component. -/
def stableLifts : Subgroup (StableComponents hQ x × Geom G) where
  carrier := {a | ∃ b : Geom (C).group, geomMap (C).hom b = geomMap q a.2 ∧
    geomMap (P).proj b = geometricPoint a.1}
  one_mem' := by
    refine ⟨1, by simp, ?_⟩
    simp [geometricPoint]
  mul_mem' := by
    rintro a b ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
    exact ⟨u * v, by simp only [Prod.snd_mul, map_mul, hu, hv],
      by rw [map_mul, hu', hv']; simp only [Prod.fst_mul, geometricPoint, map_mul]⟩
  inv_mem' := by
    rintro a ⟨u, hu, hu'⟩
    exact ⟨u⁻¹, by simp only [Prod.snd_inv, map_inv, hu],
      by rw [map_inv, hu']; simp only [Prod.fst_inv, geometricPoint, map_inv]⟩

/-- The represented component, retaining precisely the rationality needed for
stable descent. -/
def stableLiftProjection : stableLifts hQ x q →* StableComponents hQ x :=
  (MonoidHom.fst _ _).comp (stableLifts hQ x q).subtype

theorem stableLiftProjection_surjective {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : Z.toGrp ⟶ G} (h : CentralQuotient i q) :
    Function.Surjective (stableLiftProjection hQ x q) := by
  intro c
  obtain ⟨b, hb⟩ := (P).geomMap_surjective (geometricPoint c)
  obtain ⟨g, hg⟩ := inducedTorusQuotientPointSurjectivity F (AlgebraicClosure F) Z G Q i q
    h.induced h.closed h.central h.source h.target h.quotient (geomMap (C).hom b)
  exact ⟨⟨(c, g), b, hg.symm, hb⟩, rfl⟩

theorem mem_ker_stableLiftProjection (a : stableLifts hQ x q) :
    a ∈ (stableLiftProjection hQ x q).ker ↔ a.val.2 ∈ (geomMap (descendantι hQ x q)).range := by
  let := (C).closed.mono_overHom
  let := (P).affine
  have : IsAffine (P).group.X.left := isAffine_of_isAffineHom (P).group.X.hom
  have hi : Function.Injective (geometricPoint (G := (P).group)) :=
    (extend_injective F (AlgebraicClosure F) (P).group).comp (rationalCoeffEquiv F (P).group).injective
  obtain ⟨b, hb, hb'⟩ := a.property
  change a.val.1 = 1 ↔ a.val.2 ∈ (SubgroupFunctor.range (descendantι hQ x q)).carrier _
  rw [← hi.eq_iff, ← hb', show geometricPoint (1 : StableComponents hQ x) = 1 by simp [geometricPoint],
    (P).geomMap_eq_one, range_descendantι, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
  change (∃ y : Geom (identityComponent (C).group), y ≫ (identityComponentι (C).group).hom.hom = b) ↔
    ∃ y, y ≫ (neutralι hQ x).hom.hom = geomMap q a.val.2
  rw [← hb]
  apply exists_congr
  intro y
  rw [neutralι, Grp.comp_hom_hom, ← Category.assoc]
  exact (cancel_mono (C).hom.hom.hom).symm

end Langlands.Stabilization.Geometric.Descent
