import Langlands.Covering.BrylinskiDeligne.SplitCoverAssembly
import Langlands.GroupScheme.AlgebraicFundamentalGroup
import Langlands.GroupScheme.Rational.SimplyConnectedCentralizerProductProof
import Mathlib.GroupTheory.GroupExtension.Basic

/-! # The assembled extension on split reductive points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitReductiveCoverAssembly

open SplitCoverAssembly

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  (a : AlgebraicFundamentalGroup.Choice k G)

/-- The point map from the simply connected cover of the derived group to `G`. -/
abbrev derivedMap : rationalPoints a.cover →* rationalPoints G :=
  rationalPoints.map (a.covering ≫ a.derivedInclusion)

/-- The point map from the chosen maximal torus to `G`. -/
abbrev torusMap : rationalPoints a.torus.toGrp →* rationalPoints G :=
  rationalPoints.map a.inclusion

theorem torusMap_injective : Function.Injective (torusMap a) := by
  let : Mono a.inclusion.hom.hom.left := a.isMaximal.2.1.mono
  let : Mono a.inclusion.hom.hom := Over.mono_of_mono_left _
  intro t t' h
  exact (cancel_mono a.inclusion.hom.hom).mp h

/-- Over a split maximal torus, the derived-cover image and torus image
multiply onto the group of rational points. -/
theorem exists_derived_mul_torus (hsplit : IsSplitTorus a.torus.toGrp) (g : rationalPoints G) :
    ∃ c t, derivedMap a c * torusMap a t = g := by
  let : Mono a.inclusion.hom.hom.left := a.isMaximal.2.1.mono
  let : Mono a.inclusion.hom.hom := Over.mono_of_mono_left _
  have hrep : (torusCentralizer a.inclusion).IsRepresentedBy a.inclusion :=
    ⟨inferInstance,
      (maximalTorusCentralizer k G a.isCover.isConnectedReductive
        a.torus a.inclusion a.isMaximal).symm⟩
  obtain ⟨c, t, h⟩ := simplyConnectedCentralizerProduct k a.torus G a.torus.toGrp
    a.cover a.derived a.inclusion a.inclusion a.derivedInclusion a.covering a.isCover
    (a.isMaximal.isMaximalSplitTorus hsplit) hrep g
  exact ⟨c, t, h.symm⟩

variable {A H E : Type*} [Group A] [Group H] [Group E]
  (R : GroupExtension A H (rationalPoints a.cover))

/-- The restriction of the root extension to the points of the actual preimage torus. -/
abbrev RootOverlap :=
  Pullback R.rightHom (rationalPoints.map a.scInclusion)

private theorem overlap_first_mem (z : RootOverlap a R) :
    z.1.1 ∈ Overlap ((derivedMap a).comp R.rightHom) (torusMap a) := by
  let p : rationalPoints a.scPreimage := z.1.2
  let q := a.covering ≫ a.derivedInclusion
  let hpb := subgroupIntersection_isPullback q a.inclusion
  refine ⟨rationalPoints.map (subgroupIntersectionSnd q a.inclusion) p, ?_⟩
  change (p ≫ (subgroupIntersectionSnd q a.inclusion).hom.hom) ≫ a.inclusion.hom.hom =
    R.rightHom z.1.1 ≫ q.hom.hom
  rw [show R.rightHom z.1.1 = p ≫ (subgroupIntersectionFst q a.inclusion).hom.hom
      from z.property, Category.assoc, Category.assoc, hpb.w]

/-- Forgetting the point of the preimage torus identifies the geometric restriction
with the overlap used in the antidiagonal quotient. -/
def overlapEquiv :
    RootOverlap a R ≃* Overlap ((derivedMap a).comp R.rightHom) (torusMap a) := by
  let p := R.rightHom
  let q := a.covering ≫ a.derivedInclusion
  let hpb := subgroupIntersection_isPullback q a.inclusion
  apply MulEquiv.ofBijective ((pullbackFst p (rationalPoints.map a.scInclusion)).codRestrict
    _ (overlap_first_mem a R))
  constructor
  · intro x y he
    have hxy : x.1.1 = y.1.1 := congrArg Subtype.val he
    let : IsClosedImmersion a.scInclusion.hom.hom.left :=
      isClosedSubgroup_subgroupIntersectionFst q a.isMaximal.2.1
    let : Mono a.scInclusion.hom.hom := Over.mono_of_mono_left _
    have ht : x.1.2 = y.1.2 :=
      (cancel_mono a.scInclusion.hom.hom).mp
        (x.property.symm.trans ((congrArg p hxy).trans y.property))
    exact Subtype.ext (Prod.ext hxy ht)
  · intro x
    obtain ⟨t, ht⟩ := x.property
    let s : rationalPoints a.scPreimage := hpb.lift (p x) t ht.symm
    have hs : p x = rationalPoints.map a.scInclusion s := (hpb.lift_fst _ _ _).symm
    exact ⟨⟨((x : H), s), hs⟩, Subtype.ext rfl⟩

@[simp] theorem overlapEquiv_val (z : RootOverlap a R) :
    ((overlapEquiv a R z : Overlap ((derivedMap a).comp R.rightHom) (torusMap a)) : H) =
      z.1.1 := rfl

variable {R} {S : GroupExtension A E (rationalPoints a.torus.toGrp)}
  (d : Data ((derivedMap a).comp R.rightHom) (torusMap a) S)
  (hsplit : IsSplitTorus a.torus.toGrp)

include hsplit in
private theorem exists_root_mul_torus (g : rationalPoints G) :
    ∃ x t, ((derivedMap a).comp R.rightHom) x * torusMap a t = g := by
  obtain ⟨c, t, h⟩ := exists_derived_mul_torus a hsplit g
  obtain ⟨x, rfl⟩ := R.rightHom_surjective c
  exact ⟨x, t, h⟩

/-- The assembled extension of actual rational points. -/
def extension : GroupExtension A d.Cover (rationalPoints G) :=
  d.extension (torusMap_injective a) (exists_root_mul_torus a hsplit)

/-- The assembled extension is central if the torus extension has central kernel. -/
theorem extension_central (hS : S.inl.range ≤ Subgroup.center E) :
    (extension a d hsplit).inl.range ≤ Subgroup.center d.Cover :=
  d.extension_central (torusMap_injective a) (exists_root_mul_torus a hsplit) hS

/-- Pulling back the assembled extension to the maximal torus recovers
the torus extension over the identity maps on its kernel and base. -/
def torusPullbackEquiv :
    S.Equiv (pullbackExtension (extension a d hsplit) (torusMap a)) where
  toMulEquiv := d.torusPullbackEquiv (torusMap_injective a)
  inl_comm := funext fun b => Subtype.ext (Prod.ext rfl (S.rightHom_inl b))
  rightHom_comm := rfl

/-- If the overlap comparison carries the root kernel inclusion to the torus
kernel inclusion, the pullback along the derived cover recovers the root
extension over the identity maps on its kernel and base. -/
def rootPullbackEquiv
    (hkernel : ∀ b, d.comparison (overlapEquiv a R
      ((pullbackExtension R (rationalPoints.map a.scInclusion)).inl b)) = S.inl b) :
    R.Equiv (pullbackExtension (extension a d hsplit) (derivedMap a)) :=
  GroupExtension.Equiv.ofMonoidHom
    (pullbackLift _ _ d.rootFactor R.rightHom (MonoidHom.ext d.projection_rootFactor))
    (by
      apply MonoidHom.ext
      intro b
      apply Subtype.ext
      refine Prod.ext ?_ (R.rightHom_inl b)
      change d.rootFactor (R.inl b) = d.torusFactor (S.inl b)
      exact (d.factors_agree (overlapEquiv a R
        ((pullbackExtension R (rationalPoints.map a.scInclusion)).inl b))).trans
          (congrArg d.torusFactor (hkernel b)))
    rfl

end Langlands.Covering.BrylinskiDeligne.SplitReductiveCoverAssembly
