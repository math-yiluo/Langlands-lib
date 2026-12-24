import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.SplitComponent.AffineTargetBridge
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # The split component in a neutral centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (x : rationalPoints G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {i : A.toGrp ⟶ G} (hi : IsSplitComponent i)

omit [CharZero F] in
private theorem central_range_le (hi : IsCentral i) :
    SubgroupFunctor.range i ≤ G.pointCentralizer x := by
  rintro T _ ⟨t, rfl⟩
  rw [mem_pointCentralizer]
  exact (commute_of_mem_center (hi T t) _).eq

/-- The split component of the ambient group as a subtorus of the neutral
centralizer of a rational point. -/
def splitComponentLift (hi : IsSplitComponent i) :
    A.toGrp ⟶ identityComponent (fullCentralizer hG x).group := by
  let := hi.1.1.1.connectedSpace
  exact IdentityComponent.factor _ ((fullCentralizer hG x).represents.factorHom i
    (central_range_le x hi.1.2))

theorem splitComponentLift_comp : splitComponentLift hG x hi ≫ neutralι hG x = i := by
  rw [splitComponentLift, neutralι, ← Category.assoc, IdentityComponent.factor_identityComponentι]
  exact (fullCentralizer hG x).represents.factorHom_comp _ _

/-- The ellipticity condition on cocharacters implies maximality even among
central split tori of the neutral centralizer. -/
theorem splitComponentLift_maximal (hi : IsSplitComponent i) (he : IsElliptic hG x) :
    IsSplitComponent (splitComponentLift hG x hi) := by
  have hj := neutralι_closed hG x
  refine ⟨⟨⟨hi.1.1.1, hj.of_comp ?_⟩, IsCentral.of_comp hj.mono_overHom ?_⟩, ?_⟩
  · rw [splitComponentLift_comp]
    exact hi.1.1.2
  · rw [splitComponentLift_comp]
    exact hi.1.2
  intro B b hb f hf
  have hr : SubgroupFunctor.range (b ≫ neutralι hG x) ≤ GroupScheme.center G := by
    apply hb.1.1.range_le_of_cocharacters
    apply top_unique
    intro ν _ U z
    rw [← Category.assoc]
    exact he _ (hb.2.comp (CommGroupScheme.groupHom ν)) U z
  refine hi.2 B (b ≫ neutralι hG x) ⟨⟨hb.1.1, hb.1.2.comp hj⟩, fun T t => hr T ⟨t, rfl⟩⟩ f ?_
  rw [← Category.assoc, hf, splitComponentLift_comp]

/-- The cocharacter test in the weights agrees with the ellipticity condition
on global orbital representatives for semisimple points. -/
theorem elliptic_iff_isElliptic (C : Component F) (s : C.points) (hs : C.Semisimple s) :
    C.Elliptic s ↔ IsElliptic C.reductive s := by
  constructor
  · rintro ⟨_, B, b, hb, ha⟩ ν hν
    let H := identityComponent (fullCentralizer C.reductive s).group
    let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    obtain ⟨g, rfl⟩ := hb.exists_comp_eq_of_isCentral (finiteType_coordinateAlgebra H)
      ν isSplitTorus_gm hν
    rw [Category.assoc]
    exact ha.1.2.comp g
  · intro he
    obtain ⟨B, b, hb⟩ := (splitComponentStatement F C.G C.reductive).1
    refine ⟨hs, B, splitComponentLift C.reductive s hb,
      splitComponentLift_maximal C.reductive s hb he, ?_⟩
    rw [splitComponentLift_comp]
    exact hb

end Langlands.Stabilization.Geometric.Descent
