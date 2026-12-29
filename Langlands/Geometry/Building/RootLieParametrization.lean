import Langlands.Geometry.Building.KPLieLatticePointSeparation
import Langlands.Geometry.Building.SplitRootLineValue
import Langlands.GroupScheme.Rational.SteinbergRootProduct

/-! # The Lie lattice of a parametrized root group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Geometry.Building.ParahoricBuildingData

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {F : Type u} [Field F]

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of F) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of F) 1

/-- The standard additive coordinate sends `1` to the tangent `ε`. -/
private theorem gaPointLie_one :
    RelativeRoot.vectorPointLieEquiv (VectorGroup.coordinates (CommRingCat.of F) 1)
        VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of F F)
        (Additive.ofMul (GaloisPointComparison.rationalCoeffEquiv F _
          (gaRationalEquiv F (Multiplicative.ofAdd 1)))) =
      VectorGroup.standardEpsilon F := by
  let e := VectorGroup.coordinates (CommRingCat.of F) 1
  have he : RelativeRoot.IsNaturalVectorCoordinates e := VectorGroup.isNaturalVectorCoordinates
  let L := RelativeRoot.vectorLieCoordinates e he (CommAlgCat.of F F)
  have hε : L (VectorGroup.standardEpsilon F) = fun _ => (1 : CommAlgCat.of F F) :=
    L.apply_symm_apply (fun _ => 1)
  apply L.injective
  rw [hε]
  dsimp only [L, e]
  rw [RelativeRoot.vectorLieCoordinates_vectorPointLieEquiv, toMul_ofMul,
    RelativeRoot.vectorAffineCoordinates_rationalCoeffEquiv _ VectorGroup.isNaturalVectorCoordinates]
  funext j
  rw [ChevalleyRootFamily.gaRationalEquiv_eq_scalarPoint,
    VectorGroup.coordinates_scalarPoint, map_one, map_one]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- The point-to-Lie map used for the root models agrees with the intrinsic
comparison in the weight space. -/
private theorem rootPointLie_intrinsic [Smooth G.X.hom] (α : relativeRoots P.i)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1) (g : rootGroupPoints P.i α.1) :
    P.rootPointLie α hhigh g.val = (GenericLie.equiv 𝒪[F] G).symm
      (RelativeRoot.rootPointLieEquiv P.isMaximalSplitTorus.isSplitSubtorus.1 P.i
        (P.relativeRoot_ne_zero α) hhigh (Additive.ofMul g)).val := by
  have hj := P.rootGroupInclusion_isRepresentedBy α
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  have ha := P.relativeRoot_ne_zero α
  obtain ⟨v, rfl⟩ := (hj.pointsEquiv (Over.mk (𝟙 _))).surjective g
  change P.rootPointLie α hhigh (rationalPoints.map (P.rootGroupInclusion α) v) = _
  rw [P.rootPointLie_map, RelativeRoot.rootPointLieEquiv_eq_represented hS P.i ha hhigh hj]
  exact congrArg (GenericLie.equiv 𝒪[F] G).symm
    (RelativeRoot.representedRootPointLieEquiv_apply hS P.i ha hhigh hj v).symm

/-- The differential of an additive parametrization, with the standard
tangent of the source as basis and values in the generic Lie algebra. -/
def rootLieParametrization (u : VectorGroup.groupScheme (CommRingCat.of F) 1 ⟶ G) :
    F →ₗ[F] GenericLie 𝒪[F] G :=
  (GenericLie.equiv 𝒪[F] G).symm.toLinearMap.comp
    (LinearMap.toSpanSingleton F (Additive (lieKernel G F))
      (Lie.targetMapLinear u F (VectorGroup.standardEpsilon F)))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rootLieParametrization_apply (u : VectorGroup.groupScheme (CommRingCat.of F) 1 ⟶ G)
    (s : F) :
    rootLieParametrization u s =
      (GenericLie.equiv 𝒪[F] G).symm (s • Lie.targetMapLinear u F (VectorGroup.standardEpsilon F)) :=
  rfl

/-- In a representing equivariant additive coordinate, the point-to-Lie map
is given by the differential of the parametrization. -/
theorem rootPointLie_parametrization (α : relativeRoots P.i)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1)
    {u : VectorGroup.groupScheme (CommRingCat.of F) 1 ⟶ G}
    (hu : VectorGroup.IsTorusEquivariant P.i u α.1)
    (hr : (RelativeRoot.subgroup P.i α.1).IsRepresentedBy u) (s : F) :
    P.rootPointLie α hhigh (rationalPoints.map u (gaRationalEquiv F (Multiplicative.ofAdd s))) =
      (GenericLie.equiv 𝒪[F] G).symm (s • Lie.targetMapLinear u F (VectorGroup.standardEpsilon F)) := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  have ha := P.relativeRoot_ne_zero α
  refine (P.rootPointLie_intrinsic α hhigh
    (hr.pointsEquiv _ (gaRationalEquiv F (Multiplicative.ofAdd s)))).trans ?_
  apply congrArg (GenericLie.equiv 𝒪[F] G).symm
  rw [RelativeRoot.rootPointLieEquiv_eq_represented hS P.i ha hhigh hr]
  let c := RelativeRoot.weightVectorCoordinatesOfNoHigherRoots hS P.i ha hhigh hr
  have hw := hu.isWeightVectorCoordinates_subgroupAction hr
  have he := RelativeRoot.vectorPointLieEquiv_eq_of_weight hS ha c.2.property hw
    (CommAlgCat.of F F)
  refine (RelativeRoot.representedRootPointLieEquiv_apply hS P.i ha hhigh hr
    (gaRationalEquiv F (Multiplicative.ofAdd s))).trans ?_
  rw [he, VectorGroup.IsTorusEquivariant.vectorPointLieEquiv_gaRationalEquiv,
    gaPointLie_one]
  exact (Lie.targetMapLinear u F).map_smul s _

/-- For a root parametrization the differential is injective, as is the
point-to-Lie comparison on the root group. -/
theorem rootLieParametrization_injective (α : relativeRoots P.i)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1)
    {u : VectorGroup.groupScheme (CommRingCat.of F) 1 ⟶ G}
    (hu : VectorGroup.IsTorusEquivariant P.i u α.1)
    (hr : (RelativeRoot.subgroup P.i α.1).IsRepresentedBy u) :
    Function.Injective (rootLieParametrization u) := by
  intro s t h
  rw [rootLieParametrization_apply, rootLieParametrization_apply,
    ← P.rootPointLie_parametrization α hhigh hu hr,
    ← P.rootPointLie_parametrization α hhigh hu hr] at h
  apply Multiplicative.ofAdd.injective
  apply (gaRationalEquiv F).injective
  apply (hr.pointsEquiv (Over.mk (𝟙 _))).injective
  apply Subtype.ext
  exact P.rootPointLie_injOn α hhigh (hr.pointsEquiv _ _).property (hr.pointsEquiv _ _).property h

/-- For a root with no double, the root Lie lattice at nonnegative depth
is the differential image of the scalar parameters of the filtered group. -/
theorem coe_rootLie_eq_parametrization_image (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i)
    {u : VectorGroup.groupScheme (CommRingCat.of F) 1 ⟶ G}
    (hu : VectorGroup.IsTorusEquivariant P.i u α.1)
    (hr : (RelativeRoot.subgroup P.i α.1).IsRepresentedBy u) (t : NNReal) :
    ((P.lieFiltrationData hZ hU hOrder hP).rootLie x α t : Set (GenericLie 𝒪[F] G)) =
      (fun s : F => (GenericLie.equiv 𝒪[F] G).symm
        (s • Lie.targetMapLinear u F (VectorGroup.standardEpsilon F))) ''
        {s : F | rationalPoints.map u (gaRationalEquiv F (Multiplicative.ofAdd s)) ∈
          P.filtration x α t} := by
  have hhigh := P.hasNoHigherRoots_of_double_not_mem α h2a
  refine (coe_rootLie_eq_image _ x α h2a (P.rootPointLie α hhigh)
    (fun _ hg _ hh => P.rootPointLie_mul α hhigh hg hh) ?_ t).trans ?_
  · intro ψ hψ
    obtain rfl : α = P.affineRootDerivative ψ := P.eq_affineRootDerivative ψ hψ
    exact P.affineRootModelLie_eq_image hU hP ψ hhigh
      (P.rootModelLieImage_of_oneStabilizer hU hP unramifiedRootFiberOneStabilizer ψ hhigh)
  · ext X
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg' : g ∈ (RelativeRoot.subgroup P.i α.1).carrier (Over.mk (𝟙 _)) :=
        (KPApartmentData.mem_filtration.mp hg).1
      obtain ⟨v, hv⟩ := (hr.pointsEquiv _).surjective ⟨g, hg'⟩
      obtain ⟨s, rfl⟩ := (gaRationalEquiv F).surjective v
      have e : rationalPoints.map u (gaRationalEquiv F s) = g := congrArg Subtype.val hv
      subst g
      exact ⟨s.toAdd, hg, (P.rootPointLie_parametrization α hhigh hu hr s.toAdd).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨rationalPoints.map u (gaRationalEquiv F (Multiplicative.ofAdd s)),
        hs, P.rootPointLie_parametrization α hhigh hu hr s⟩

/-- The linear coordinate belongs to a filtered root Lie lattice precisely
when the corresponding group coordinate belongs to the filtered root group. -/
theorem rootLieParametrization_mem_iff (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i)
    {u : VectorGroup.groupScheme (CommRingCat.of F) 1 ⟶ G}
    (hu : VectorGroup.IsTorusEquivariant P.i u α.1)
    (hr : (RelativeRoot.subgroup P.i α.1).IsRepresentedBy u) (t : NNReal) (s : F) :
    rootLieParametrization u s ∈ (P.lieFiltrationData hZ hU hOrder hP).rootLie x α t ↔
      rationalPoints.map u (gaRationalEquiv F (Multiplicative.ofAdd s)) ∈ P.filtration x α t := by
  rw [← SetLike.mem_coe, P.coe_rootLie_eq_parametrization_image hZ hU hOrder hP x α h2a hu hr t]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain rfl : w = s := P.rootLieParametrization_injective α
      (P.hasNoHigherRoots_of_double_not_mem α h2a) hu hr he
    exact hw
  · exact fun hs => ⟨s, hs, rfl⟩

end Langlands.Geometry.Building.ParahoricBuildingData
