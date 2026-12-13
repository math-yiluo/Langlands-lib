import Langlands.GroupScheme.Reductive.GeneralLinearIsReductiveProof
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonal
import Langlands.GroupScheme.RelativeLevi.DynamicReductiveQuotient
import Langlands.GroupScheme.RelativeLevi.BorelOfTorusCentralizer
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.SubgroupFunctor.OpenEquality

/-! # Recognition of a split Borel pair in block matrix coordinates -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.GroupScheme.GeneralLinear

variable {R : CommRingCat.{u}} {G P : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}

/-- A closed realization as a general linear block Levi, with the diagonal and
triangular subgroups given by a second, injective system of weights. -/
structure BlockPresentation (t : T.toGrp ⟶ G) (p : P ⟶ G) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  j : G ⟶ groupScheme I R
  w : I → ℤ
  e : I → ℤ
  distinct : Function.Injective e
  closed : IsClosedSubgroup j
  torus_closed : IsClosedSubgroup t
  triangular_closed : IsClosedSubgroup p
  blocks : SubgroupFunctor.range j = blockLevi I R w
  diagonal : SubgroupFunctor.range (t ≫ j) = blockLevi I R e
  triangular : SubgroupFunctor.range p = (blockParabolic I R e).comap j

attribute [instance] BlockPresentation.finite BlockPresentation.dec

namespace BlockPresentation

variable {t : T.toGrp ⟶ G} {p : P ⟶ G} (D : BlockPresentation t p)

include D in
theorem reductive : IsReductive G := by
  have : IsClosedImmersion D.j.hom.hom.left := D.closed
  refine Dynamic.isReductive_centralizer (isReductiveStatement D.I R)
    (diagonalCocharacter D.I R D.w) D.j D.closed ⟨Over.mono_of_mono_left _, ?_⟩
  rw [centralizer_diagonalCocharacter, D.blocks]

theorem diagonal_range : SubgroupFunctor.range (t ≫ D.j) =
    SubgroupFunctor.range (diagonalTorus D.I R) := by
  rw [D.diagonal]
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro x
  rw [mem_blockLevi, SubgroupFunctor.mem_range]
  constructor
  · intro hx
    have hd : IsDiagonalGL (pointsEquiv D.I R U x) := fun i j h => hx i j (D.distinct.ne h)
    refine ⟨(splitTorus.pointsEquiv (ULift.{u} D.I) U).symm (diagUnits hd), ?_⟩
    apply (pointsEquiv D.I R U).injective
    rw [pointsEquiv_diagonalTorus, MulEquiv.apply_symm_apply, diagonalTorusUnits_diagUnits]
  · rintro ⟨z, rfl⟩ i j h
    exact isDiagonalGL_diagonalTorus D.I R z i j (mt (congrArg D.e) h)

include D in
theorem split : IsSplitTorus T.toGrp := by
  have : IsClosedImmersion (t ≫ D.j).hom.hom.left := D.torus_closed.comp D.closed
  have h₁ : (SubgroupFunctor.range (diagonalTorus D.I R)).IsRepresentedBy (t ≫ D.j) :=
    ⟨Over.mono_of_mono_left _, D.diagonal_range⟩
  have h₂ : (SubgroupFunctor.range (diagonalTorus D.I R)).IsRepresentedBy (diagonalTorus D.I R) :=
    ⟨inferInstance, rfl⟩
  exact ⟨ULift.{u} D.I, inferInstance, ⟨h₁.isoOfIsRepresentedBy h₂⟩⟩

theorem cocharacter_le : SubgroupFunctor.range (diagonalCocharacter D.I R D.e) ≤
    SubgroupFunctor.range (t ≫ D.j) := by
  rw [D.diagonal]
  intro U x hx
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [mem_blockLevi, pointsEquiv_diagonalCocharacter]
  intro i j h
  exact Matrix.diagonal_apply_ne _ (mt (congrArg D.e) h)

/-- The diagonal cocharacter with distinct weights, lifted to the given torus. -/
def regularCocharacter : cocharacterLattice T := by
  have : IsClosedImmersion (t ≫ D.j).hom.hom.left := D.torus_closed.comp D.closed
  exact Additive.ofMul (SubgroupFunctor.rangeFactor _ _ D.cocharacter_le)

theorem regularCocharacter_comp : CommGroupScheme.groupHom D.regularCocharacter ≫ t ≫ D.j =
    diagonalCocharacter D.I R D.e := by
  have : IsClosedImmersion (t ≫ D.j).hom.hom.left := D.torus_closed.comp D.closed
  exact SubgroupFunctor.rangeFactor_comp _ _ D.cocharacter_le

theorem centralizer : Dynamic.centralizer (CommGroupScheme.groupHom D.regularCocharacter ≫ t) =
    SubgroupFunctor.range t := by
  rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup _ D.j D.closed, Category.assoc,
    D.regularCocharacter_comp, centralizer_diagonalCocharacter, ← D.diagonal]
  have : IsClosedImmersion D.j.hom.hom.left := D.closed
  have : Mono D.j.hom.hom := Over.mono_of_mono_left _
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range,
    Grp.comp_hom_hom]
  simp only [← Category.assoc, cancel_mono]

theorem parabolic : (Dynamic.parabolic (CommGroupScheme.groupHom D.regularCocharacter ≫ t)).IsRepresentedBy p := by
  have : IsClosedImmersion p.hom.hom.left := D.triangular_closed
  refine ⟨Over.mono_of_mono_left _, ?_⟩
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ D.j D.closed, Category.assoc,
    D.regularCocharacter_comp, parabolic_diagonalCocharacter, D.triangular]

include D in
theorem selfCentralizing : torusCentralizer t = SubgroupFunctor.range t := by
  refine le_antisymm ?_ (range_le_torusCentralizer t)
  rw [← D.centralizer, ← torusCentralizer_gm_eq_dynamicCentralizer]
  intro U x hx V a z
  simpa only [Grp.comp_hom_hom, Category.assoc] using
    hx V a (z ≫ (CommGroupScheme.groupHom D.regularCocharacter).hom.hom)

include D in
theorem maximal : IsFibrewiseMaximalTorus t := by
  intro s
  let b := (Spec R).fromSpecResidueField s
  apply isMaximalTorus_of_torusCentralizer_eq (D.split.baseChange b).isTorus
    (D.torus_closed.baseChange b)
  exact (torusCentralizer_baseChange b t).trans
    ((congrArg (fun F : SubgroupFunctor G => F.baseChange b) D.selfCentralizing).trans
      (SubgroupFunctor.range_baseChangeHom b t).symm)

include D in
theorem borel : IsRelativeBorelSubgroup p :=
  isRelativeBorelSubgroup_of_torusCentralizer D.reductive D.split t D.torus_closed
    D.maximal D.regularCocharacter D.centralizer p D.parabolic

theorem radical {k : Type u} [Field k] {G P U : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G} {p : P ⟶ G}
    (D : BlockPresentation t p) (hG : IsConnectedReductive G)
    (r : U ⟶ P) (hr : IsClosedSubgroup r)
    (h : SubgroupFunctor.range (r ≫ p) = (blockUnipotent D.I (CommRingCat.of k) D.e).comap D.j) :
    LeviSubgroup.IsGeometricUnipotentRadical r := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsClosedImmersion p.hom.hom.left := D.triangular_closed
  have : IsAffineHom P.X.hom := by rw [← Over.w p.hom.hom]; infer_instance
  apply IsGeometricUnipotentRadical.leviSubgroup
  apply dynamicGeometricUnipotentRadical k G hG _ P U p r D.parabolic
  have : IsClosedImmersion (r ≫ p).hom.hom.left := hr.comp D.triangular_closed
  refine ⟨Over.mono_of_mono_left _, ?_⟩
  rw [Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ D.j D.closed, Category.assoc,
    D.regularCocharacter_comp, unipotent_diagonalCocharacter, h]

end BlockPresentation

end Langlands.GroupScheme
