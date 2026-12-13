import Langlands.BaseChange.Unitary.SimpleRootBallContraction
import Langlands.GroupScheme.IntegralModel.CongruenceIndex
import Langlands.GroupScheme.Lie.IntegralModelDimension
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Rational.RootSubgroupRealizationProof
import Langlands.GroupScheme.Rational.RootSubgroupUniquenessProof

/-! # Reduction indices on root subgroups -/
noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

open RelativeRoot

open Langlands.AlgebraicGeometry.PointTopology

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.model.group.X.hom := M.model_reductive.smooth

open IntegralModel IntegralModel.DynamicModels

set_option quotPrecheck false in
local notation "bK" => Spec.algebraMap ↥𝒪[k] k

private theorem root_card {F : Type u} [Field F] [Finite F]
    {H U : FieldGroup F} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [IsAffineHom U.X.hom] [Smooth U.X.hom] [ConnectedSpace U.X.left]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsSplitTorus S.toGrp)
    (i : S.toGrp ⟶ H) (a : characterLattice S) (ha : a ≠ 0)
    (j : U ⟶ H) (hj : (subgroup i a).IsRepresentedBy j) :
    Nat.card (rationalPoints U) = Nat.card F ^ Lie.dimension U := by
  have hLie : HasLieImage (subgroup i a) (positiveWeightSpan i a) := by
    rw [← semigroupWeightSpan_cyclicTail_one_conjugation]
    exact hasLieImage_subgroup i a hS ha
  let b := subgroupAction i a j hj
  have hzero : actionWeightSpace b 0 = ⊥ :=
    subgroupAction_zero_weightSpace_eq_bot_of_hasLieImage i a hS j hj hLie ha
  have hu : IsUnipotent U :=
    torusActionUnipotence F U inferInstance inferInstance inferInstance S hS b hzero
  obtain ⟨n, hn⟩ := torusActionSplitUnipotence F U inferInstance inferInstance inferInstance
    hu S hS b hzero
  rw [HasSplitSeries.lieDimension_eq n _ hn, HasSplitSeries.card_rationalPoints n _ hn]

private theorem closed_index {A L : Type u} [CommRing A] [IsDomain A] [Field L]
    [Algebra A L] [IsFractionRing A L] [HenselianLocalRing A]
    {H U : FieldGroup L} (N : IntegralModel A L H) (P : IntegralModel A L U)
    {f : U ⟶ H} (φ : P.Hom N f) (hc : IsClosedSubgroup φ.hom) (hp : P.IsSmooth) :
    N.congruenceSubgroup.relIndex (P.integralPoints.map (rationalPoints.map f)) =
      Nat.card (rationalPoints P.specialFibre) := by
  have hinj : Function.Injective (rationalPoints.map φ.specialFibreMap) := by
    have : Mono φ.specialFibreMap.hom.hom.left := (hc.baseChange (residueBaseMap A)).mono
    intro x y he
    apply Over.OverMorphism.ext
    apply (cancel_mono φ.specialFibreMap.hom.hom.left).mp
    exact congrArg Over.Hom.left he
  rw [← Subgroup.relIndex_comap, ← P.relIndex_congruenceSubgroupAt_one hp,
    congruenceSubgroupAt_one, Subgroup.relIndex, Subgroup.relIndex]
  congr 1
  ext x
  obtain ⟨x, ⟨u, rfl⟩⟩ := x
  change rationalPoints.map f (P.integralPointMap u) ∈ N.congruenceSubgroup ↔
    P.integralPointMap u ∈ P.congruenceSubgroup
  rw [← φ.integralPointMap_naturality, mem_congruenceSubgroup, mem_congruenceSubgroup]
  simp only [N.integralPointMap_injective.eq_iff, P.integralPointMap_injective.eq_iff,
    exists_eq_right, φ.reduction_naturality, map_eq_one_iff _ hinj]

open IntegralModel.SplitRoot

private theorem root_index {A L : Type u} [CommRing A] [IsDomain A] [Field L]
    [Algebra A L] [IsFractionRing A L] [HenselianLocalRing A] [Finite (IsLocalRing.ResidueField A)]
    {H : FieldGroup L} [IsAffineHom H.X.hom] (N : IntegralModel A L H) [Smooth N.group.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of A))} (hS : IsSplitTorus S.toGrp)
    (i : S.toGrp ⟶ N.group) (a : characterLattice S) (ha : a ≠ 0) :
    let F := subgroup (N.genericHom i) (characterLattice.baseChange (Spec.algebraMap A L) S a)
    N.congruenceSubgroup.relIndex (N.integralPoints ⊓ F.carrier (Over.mk (𝟙 _))) =
      Nat.card (IsLocalRing.ResidueField A) ^ Module.finrank L (tangentSubmodule F) := by
  dsimp only
  let P := model N hS i a ha
  have hp := model_isSmooth N hS i a ha
  have hc := integral_properties N hS i a ha
  let b := residueBaseMap A
  let : IsAffineHom (genericGroup N hS i a ha).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd (integralGroup N hS i a ha).X.hom
      (Spec.algebraMap A L)))
  let : IsAffineHom P.specialFibre.X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd (integralGroup N hS i a ha).X.hom b))
  let : Smooth P.specialFibre.X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd (integralGroup N hS i a ha).X.hom b))
  let : GeometricallyConnected (integralGroup N hS i a ha).X.hom := hc.2.2.2.2
  let : GeometricallyConnected P.specialFibre.X.hom :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd (integralGroup N hS i a ha).X.hom b))
  let : ConnectedSpace P.specialFibre.X.left :=
    GeometricallyConnected.connectedSpace _ P.specialFibre.X.hom.isOpenMap
  let : Smooth N.specialFibre.X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd N.group.X.hom b))
  let : IsAffineHom N.specialFibre.X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd N.group.X.hom b))
  have hr := hc.1.baseChange b
  rw [← subgroup_baseChange] at hr
  let he := characterLattice.baseChangeEquiv b S hS
  have ha' : characterLattice.baseChange b S a ≠ 0 := (map_ne_zero_iff he he.injective).mpr ha
  rw [← map_integralPoints_eq N hS i a ha, closed_index N P (inclusion N hS i a ha)
    (inclusion_isClosedSubgroup N hS i a ha) hp, root_card (H := N.specialFibre) (U := P.specialFibre)
      (S := (CommGroupScheme.baseChange b).obj S) (hS.baseChange b) _ _ ha' _ hr,
    lieDimension_specialFibre_eq P hp, finrank_tangentSubmodule_eq_of_isRepresentedBy _ _
      (isRepresentedBy_genericHom N hS i a ha)]
  rfl

variable {D} (E : Extension D)

include E in
theorem Extension.index_ray {a : characterLattice D.split} (ha : a ≠ 0) :
    (onRay D a (levelOne M)).relIndex (onRay D a B.level.subgroup) =
      T.q ^ Module.finrank k (tangentSubmodule (subgroup D.splitInclusion a)) := by
  let : HenselianLocalRing ↥𝒪[k] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  have h := root_index M.model E.split E.j (E.char a)
    ((map_ne_zero_iff E.char E.char.injective).mpr ha)
  dsimp only at h
  rw [E.subgroup_eq] at h
  have hJ : onRay D a (levelOne M) = M.model.congruenceSubgroup.comap (rootPts D a).subtype := by
    ext x; exact mem_one M x.val
  have hK : onRay D a B.level.subgroup = M.model.integralPoints.comap (rootPts D a).subtype := by
    ext x; exact mem_level M x.val
  rw [hJ, hK, Subgroup.relIndex_comap, Subgroup.map_comap_eq, Subgroup.range_subtype,
    inf_comm, D.q_eq]
  exact h

variable [IsTopologicalGroup G] {i : Fin R.count} {b : characterLattice D.split} (hb : IsBase D i b)
    (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
    (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (n : B.WeylRepresentative) (hn : n.classOf = R.reflection i)

include hν hP hb hn E in
theorem Extension.index_radical (hi : i ∈ R.simple) :
    ((levelOne M).subgroupOf (B.intertwiningRadical n)).relIndex
      (B.level.subgroup.subgroupOf (B.intertwiningRadical n)) =
      T.q ^ Module.finrank k (tangentSubmodule (subgroup D.splitInclusion b)) := by
  have ha := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (mem_base D hb)).1.1
  rw [← E.index_ray ha, onRay, onRay, Subgroup.subgroupOf, Subgroup.subgroupOf,
    Subgroup.relIndex_comap, Subgroup.relIndex_comap, Subgroup.map_comap_eq,
    Subgroup.map_comap_eq, Subgroup.range_subtype, MonoidHom.range_comp,
    Subgroup.range_subtype, rootPts_map D hb ν hν hP n hn hi]

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
