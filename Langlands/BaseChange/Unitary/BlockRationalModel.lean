import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility
import Langlands.GroupScheme.RelativeLevi.BlockBorelCover
import Langlands.GroupScheme.Rational.RootConeIntersectionDescent

/-! # Rational Borel models from integral block diagrams and point comparisons -/

set_option autoImplicit false
noncomputable section

universe u
open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]

set_option quotPrecheck false in
local notation "R" => ↥𝒪[k]
local notation "a" => Spec.algebraMap R k
local notation "F" => GroupScheme.baseChange a
local notation "S" => Spec (CommRingCat.of R)

/-- The comparisons on points of a split étale local model, expressed on the
integral schemes tested over the field and the ring of integers. -/
structure BlockModelPoints (k : Type u) [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] (B : BorelData G) where
  ambient : GroupScheme (Spec (CommRingCat.of ↥𝒪[k]))
  upper : GroupScheme (Spec (CommRingCat.of ↥𝒪[k]))
  diag : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[k]))
  i : diag.toGrp ⟶ upper
  p : upper ⟶ ambient
  δ : upper ⟶ diag.toGrp
  cover : BlockBorelCover (T := diag) (i ≫ p) p δ
  equiv : (Over.mk (Spec.algebraMap ↥𝒪[k] k) ⟶ ambient.X) ≃* G
  topology :
    let b := Spec.algebraMap ↥𝒪[k] k
    let H := (GroupScheme.baseChange b).obj ambient
    letI : IsAffineHom H.X.hom := (cover.pair.1.isConnectedReductive_baseChange b).isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : TopologicalSpace (rationalPoints H) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology k H.X
    IsHomeomorph ((baseChangeBasePointsEquiv b ambient).trans equiv)
  level (x : Over.mk (Spec.algebraMap ↥𝒪[k] k) ⟶ ambient.X) : equiv x ∈ B.level.subgroup ↔
    ∃ y : rationalPoints ambient, Spec.algebraMap ↥𝒪[k] k ≫ y.left = x.left
  torus (x : Over.mk (Spec.algebraMap ↥𝒪[k] k) ⟶ ambient.X) : equiv x ∈ B.borel.M ↔
    x ∈ (SubgroupFunctor.range (i ≫ p)).carrier _
  borel (x : Over.mk (Spec.algebraMap ↥𝒪[k] k) ⟶ ambient.X) : equiv x ∈ B.borel.P ↔
    x ∈ (SubgroupFunctor.range p).carrier _
  radical (x : Over.mk (Spec.algebraMap ↥𝒪[k] k) ⟶ ambient.X) : equiv x ∈ B.borel.U ↔
    x ∈ (SubgroupFunctor.range (kernelι δ ≫ p)).carrier _

namespace BlockModelPoints

variable {B : BorelData G} (D : BlockModelPoints k B)

/-- The point identification on the actual generic fibre. -/
def points : rationalPoints ((F).obj D.ambient) ≃* G :=
  (baseChangeBasePointsEquiv a D.ambient).trans D.equiv

/-- The ambient model with tautological generic fibre. -/
def model : IntegralModel R k ((F).obj D.ambient) := by
  have := D.cover.pair.1.smooth
  exact { group := D.ambient, affine := D.cover.pair.1.isAffineHom, genericIso := Iso.refl _ }

/-- The upper group is smooth by the relative Borel property. -/
def upperModel : IntegralModel R k ((F).obj D.upper) := by
  have := D.cover.pair.2.2.2.2.2.isRelativeParabolicSubgroup.smooth
  have : IsAffineHom D.ambient.X.hom := D.cover.pair.1.isAffineHom
  have : IsClosedImmersion D.p.hom.hom.left := D.cover.pair.2.2.1
  have : IsAffineHom D.upper.X.hom := by rw [← Over.w D.p.hom.hom]; infer_instance
  exact { group := D.upper, genericIso := Iso.refl _ }

private theorem map_eq (L : Subgroup G) {H : FieldGroup k} (f : H ⟶ (F).obj D.ambient)
    (h : ∀ x : rationalPoints ((F).obj D.ambient), D.points x ∈ L ↔
      x ∈ (SubgroupFunctor.range f).carrier _) :
    (rationalPoints.map f).range.map D.points.toMonoidHom = L := by
  ext y
  obtain ⟨x,rfl⟩ := D.points.surjective y
  rw [h, Subgroup.mem_map_equiv]
  simp only [MulEquiv.symm_apply_apply]
  rfl

private theorem map_range {H : GroupScheme S} (f : H ⟶ D.ambient) (L : Subgroup G)
    (h : ∀ x : Over.mk a ⟶ D.ambient.X, D.equiv x ∈ L ↔
      x ∈ (SubgroupFunctor.range f).carrier _) :
    (rationalPoints.map ((F).map f)).range.map D.points.toMonoidHom = L := by
  apply D.map_eq
  intro x
  rw [baseChangeBasePointsEquiv_mem_range]
  exact h _

private theorem level_eq : D.model.integralPoints.map D.points.toMonoidHom = B.level.subgroup := by
  ext y
  obtain ⟨x,rfl⟩ := D.points.surjective y
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, IntegralModel.mem_integralPoints]
  refine Iff.trans ?_ (D.level (baseChangeBasePointsEquiv a D.ambient x)).symm
  apply exists_congr
  intro z
  change baseChangeSectionHom a D.ambient z ≫ 𝟙 _ = x ↔ _
  rw [Category.comp_id, ← (baseChangeBasePointsEquiv a D.ambient).injective.eq_iff]
  rw [← baseChangeSectionHom_fst a D.ambient z, ← baseChangeBasePointsEquiv_left]
  exact ⟨fun h => congrArg Over.Hom.left h, fun h => Over.OverMorphism.ext h⟩

private theorem radical_eq :
    (rationalPoints.map (kernelι ((F).map D.δ) ≫ (F).map D.p)).range.map
      D.points.toMonoidHom = B.borel.U := by
  apply D.map_eq
  intro x
  change D.equiv (baseChangeBasePointsEquiv a D.ambient x) ∈ B.borel.U ↔ _
  rw [D.radical, ← baseChangeBasePointsEquiv_mem_range, Functor.map_comp,
    ← kernelBaseChangeIso_hom_ι, Category.assoc, SubgroupFunctor.range_iso_comp]

set_option maxHeartbeats 800000 in
/-- Use the generic fibres for all three groups, and take the kernel of the
generic diagonal projection for the unipotent radical. -/
def rationalBorelModel : RationalBorelModel k B where
  group := (F).obj D.ambient
  reductive := D.cover.pair.1.isConnectedReductive_baseChange a
  model := D.model
  model_reductive := D.cover.pair.1
  points := D.points
  topology := D.topology
  level_eq := D.level_eq
  torus := (CommGroupScheme.baseChange a).obj D.diag
  borel := (F).obj D.upper
  torusToBorel := (F).map D.i
  borelMap := (F).map D.p
  isBorelPair := by
    have h := D.cover.pair.fieldPoint a
    rw [Functor.map_comp] at h
    exact h
  integralBorel := D.upperModel
  integralBorelMap := ⟨D.p, by change (F).map D.p ≫ 𝟙 _ = 𝟙 _ ≫ (F).map D.p; simp⟩
  integralBorel_closed := D.cover.pair.2.2.1
  integralTorus := D.diag
  integralTorus_isTorus := D.cover.pair.2.2.2.1
  integralTorusToBorel := D.i
  integralTorus_closed := D.cover.pair.2.1
  integralTorusGenericIso := Iso.refl _
  integralTorus_generic := by
    change (F).map D.i ≫ 𝟙 _ = 𝟙 _ ≫ (F).map D.i
    simp
  specialFibre_borelPair := D.cover.pair.fieldPoint (IntegralModel.residueBaseMap R)
  borel_affine := by
    have : IsAffineHom D.upper.X.hom := D.upperModel.affine
    exact inferInstanceAs (IsAffineHom (Limits.pullback.snd D.upper.X.hom a))
  radical := kernel ((F).map D.δ)
  radicalMap := kernelι ((F).map D.δ)
  isRadical := D.cover.radical a
  torus_eq := by
    have h := D.map_range _ _ D.torus
    rw [Functor.map_comp] at h
    exact h
  borel_eq := D.map_range _ _ D.borel
  radical_eq := D.radical_eq

end BlockModelPoints
end Langlands.BaseChange.Unitary.PrincipalSeries
