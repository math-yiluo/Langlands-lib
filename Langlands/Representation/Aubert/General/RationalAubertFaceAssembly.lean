import Langlands.Representation.Aubert.General.RationalAubertFaceIso
import Langlands.Representation.Aubert.General.InertiaInductionCompression

/-! # Assembly of the finite-length Jacquet comparison -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
universe u v
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology
open SmoothRep


private def descendJacquetIso {A B C R : Type*}
    [Category* A] [Category* B] [Category* C] [Category* R]
    (E : B ≌ C) (F : A ⥤ R) (P Q : R ⥤ B) (U : R ⥤ R) (D : C ⥤ C)
    (e : F ⋙ (Q ⋙ E.functor) ⋙ D ≅ F ⋙ U ⋙ P ⋙ E.functor) :
    F ⋙ U ⋙ P ≅ F ⋙ Q ⋙ E.functor ⋙ D ⋙ E.inverse :=
  let j : F ⋙ U ⋙ P ≅ (F ⋙ U ⋙ P ⋙ E.functor) ⋙ E.inverse :=
    Functor.isoWhiskerLeft (F ⋙ U ⋙ P) E.unitIso
  j ≪≫ Functor.isoWhiskerRight e.symm E.inverse

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

variable [Mono i.hom.hom.left] [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] [T2Space (RationalPoint k G.X)]

variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "roots" => relativeRootSystem k G hG T i hi
local notation "bK" => leviRationalPointHomeomorph i ν K

/-- Assemble the face isomorphisms for the finite-length blocks on the Levi scheme. -/
def rationalAubertFaceAssembly (hex : RationalAubertExactStatement.{u,v})
    (hs : ∀ X : aubertReps.{u,v} hG, X.IsIrreducible →
      repLength ((aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj X).representation =
      repLength ((aubertFaceTarget.{u,v} hG i ν hi hν K).obj X).representation) :
    (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).ι ⋙
        aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ ≅
    (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).ι ⋙
        aubertFaceTarget.{u,v} hG i ν hi hν K := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let hP := rationalAubertDecomposition.{u,v} hG i ν hi hν
  let Q := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
  refine glueBlockIsos hP (aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ)
    (aubertFaceTarget.{u,v} hG i ν hi hν K) Q (fun X q =>
      rationalAubertFaceIso.{u,v} hG i ν hi hν K n hn ζ hζ hex hs q.out
        (blockObject hP q X.obj) (blockObject_mem hP q X.obj)
        (blockFunctor_preservesFiniteLength hP q X.obj X.property)) ?_
  intro X Y f q
  exact rationalAubertFaceApp_natural.{u,v} hG i ν hi hν K n hn ζ hζ q.out
    (blockObject_mem hP q X.obj) (blockFunctor_preservesFiniteLength hP q X.obj X.property)
    (blockObject_mem hP q Y.obj) (blockFunctor_preservesFiniteLength hP q Y.obj Y.property)
    ((blockFunctor hP q).map f.hom)

/-- Transport the assembled isomorphism to the literal Levi and orient it from
    standard restriction of the dual to the dual of opposite restriction. -/
def rationalAubertJacquetIsoOfLengths (hex : RationalAubertExactStatement.{u,v})
    (hs : ∀ X : aubertReps.{u,v} hG, X.IsIrreducible →
      repLength ((aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj X).representation =
      repLength ((aubertFaceTarget.{u,v} hG i ν hi hν K).obj X).representation) :
    (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).ι ⋙
        rationalAubertFunctor.{u,v} hG i ν hi hν ⋙
        jacquetFunctor.{u,max (u+1) v} (std K) (closedU K) ≅
    (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).ι ⋙
        jacquetFunctor.{u,max (u+1) v}
          (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
          (isClosed_oppositeUnipotent_localField i ζ) ⋙
        rationalLeviAubertFunctor.{u,v} hG i ν hi hν K := by
  let E := pullbackEquivalence.{u,u,max (u+1) v} bK
  let F := (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).ι
  let P := jacquetFunctor.{u,max (u+1) v} (std K) (closedU K)
  let Q := jacquetFunctor.{u,max (u+1) v}
    (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
    (isClosed_oppositeUnipotent_localField i ζ)
  let e := rationalAubertFaceAssembly.{u,v} hG i ν hi hν K n hn ζ hζ hex hs
  let d := descendJacquetIso E F P Q (rationalAubertFunctor.{u,v} hG i ν hi hν)
    (rationalAubertFunctor.{u,v} hL (iL) ν hiL hνL) e
  exact d

end Langlands.Aubert.General.RationalPointFamily
