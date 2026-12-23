import Langlands.Representation.Aubert.General.RationalAubertFace
import Langlands.Representation.Aubert.Twisted.RankFace

/-! # The sign of the Aubert face comparison between two supports -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
open CategoryTheory
universe u v uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  {θ : G ≃ₜ* G} {σ : B ≃ₜ* B}

namespace Transport
variable {X X' Y Y' : SmoothRep.{0,uG,uV} ℂ G} (T : Transport θ Y Y') (e : X ≅ Y) (e' : X' ≅ Y')

/-- Express a transport in the coordinates of two isomorphic representations. -/
def viaIso : Transport θ X X' where
  lin := (SmoothRep.hom e'.inv).toLinearMap.comp (T.lin.comp (SmoothRep.hom e.hom).toLinearMap)
  comm g x := by
    change SmoothRep.hom e'.inv (T.lin (SmoothRep.hom e.hom (X.representation g x))) =
      X'.representation (θ g) (SmoothRep.hom e'.inv (T.lin (SmoothRep.hom e.hom x)))
    rw [Representation.IntertwiningMap.isIntertwining, T.comm,
      Representation.IntertwiningMap.isIntertwining]

theorem viaIso_hom (x : X) :
    SmoothRep.hom e'.hom ((T.viaIso e e').lin x) = T.lin (SmoothRep.hom e.hom x) :=
  congrArg (fun f => SmoothRep.hom f (T.lin (SmoothRep.hom e.hom x))) e'.inv_hom_id

theorem viaIso_inv (y : Y) :
    (T.viaIso e e').lin (SmoothRep.hom e.inv y) = SmoothRep.hom e'.inv (T.lin y) := by
  have he := congrArg (fun f => SmoothRep.hom f y) e.inv_hom_id
  change SmoothRep.hom e.hom (SmoothRep.hom e.inv y) = y at he
  change SmoothRep.hom e'.inv (T.lin (SmoothRep.hom e.hom (SmoothRep.hom e.inv y))) = _
  rw [he]

theorem zero_square (S : Transport θ X X') (z : ℂ) (x : X) :
    T.lin (SmoothRep.hom (0 : X ⟶ Y) x) = z • SmoothRep.hom (0 : X' ⟶ Y') (S.lin x) := by
  change T.lin 0 = z • (0 : Y')
  rw [map_zero, smul_zero]

end Transport

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G} {b : B ≃ₜ* M} (R : LeviCompatibility P U b θ σ)
  (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
  {A A' X X' : SmoothRep.{0,uG,uV} ℂ B} {C C' Y Y' : SmoothRep.{0,uG,uV} ℂ G}

local notation "r" => coarseJacquet d hu b

/-- Pass a signed comparison to isomorphic models on both sides, with Jacquet
restriction on the target. -/
theorem LeviCompatibility.restrict_viaIso (S : Transport σ X X') (T : Transport θ Y Y')
    (e : A ≅ X) (e' : A' ≅ X') (a : C ≅ Y) (a' : C' ≅ Y')
    (f : X ⟶ (r).obj Y) (f' : X' ⟶ (r).obj Y') (z : ℂ)
    (hf : ∀ x, (R.restrict d hu T).lin (SmoothRep.hom f x) = z • SmoothRep.hom f' (S.lin x))
    (v : A) :
    (R.restrict d hu (T.viaIso a a')).lin (SmoothRep.hom (e.hom ≫ f ≫ (r).map a.inv) v) =
      z • SmoothRep.hom (e'.hom ≫ f' ≫ (r).map a'.inv) ((S.viaIso e e').lin v) := by
  have h := R.restrict_square d hu T (T.viaIso a a') a.inv a'.inv 1
    (fun y => by rw [T.viaIso_inv, one_smul])
  change (R.restrict d hu (T.viaIso a a')).lin (SmoothRep.hom ((r).map a.inv)
      (SmoothRep.hom f (SmoothRep.hom e.hom v))) = z • SmoothRep.hom ((r).map a'.inv)
      (SmoothRep.hom f' (SmoothRep.hom e'.hom ((S.viaIso e e').lin v)))
  rw [h, one_smul, hf, map_smul, S.viaIso_hom]

end Langlands.Aubert.Twisted

open AlgebraicGeometry Finset MeasureTheory
namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

open Twisted

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
  [Mono i.hom.hom.left]

local notation "roots" => relativeRootSystem k G hG T i hi

/-- The support isomorphism expressed at a specified common rank. -/
def rationalAubertIsoAtRank (I : Finset (SimpleRoot i ν)) (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A) (t : ℕ) (ht : I.card = t) :
    (rationalAubertFunctor.{u,v} hG i ν hi hν).obj A ≅
      (rationalAubertRankFunctor.{u,v} hG i ν hi hν t).obj A := by
  subst t
  exact rationalAubertIsoSharp.{u,v} hG i ν hi hν I hA

variable [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

variable [T2Space (RationalPoint k G.X)]
variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "rootsL" => relativeRootSystem k _ hL T (iL) hiL
local notation "bK" => leviRationalPointHomeomorph i ν K
local notation "rQ" => coarseJacquet
  (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
  (isClosed_oppositeUnipotent_localField i ζ) bK
local notation "rP" => coarseJacquet (std K) (closedU K) bK

variable (I : Finset (SimpleRoot i ν)) (A : aubertReps.{u,v} hG)
  (hA : rationalAubertSupport hG i ν hi hν I A) (hfA : A.HasFiniteLength)

/-- The opposite restriction isomorphism expressed at the common rank. -/
def rationalAubertFaceLeviAtRank (hA : rationalAubertSupport hG i ν hi hν I A)
    (hfA : A.HasFiniteLength) (t : ℕ) (ht : I.card = t) :
    (rationalAubertFunctor.{u,v} hL (iL) ν hiL hνL).obj ((rQ).obj A) ≅
      (rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t).obj ((rQ).obj A) := by
  subst t
  exact rationalAubertFaceLeviIso.{u,v} hG i ν hi hν K ζ hζ I A hA hfA

private theorem faceApp_atRank (t : ℕ) (ht : I.card = t) (hle : t ≤ K.card) :
    rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfA =
      (rationalAubertFaceLeviAtRank.{u,v} hG i ν hi hν K ζ hζ I A hA hfA t ht).hom ≫
      (rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t hle).app A ≫
      (rP).map (rationalAubertIsoAtRank.{u,v} hG i ν hi hν I A hA t ht).inv := by
  subst t
  unfold rationalAubertFaceApp
  rw [dite_eq_left hle]
  rfl

private theorem faceApp_zero (t : ℕ) (ht : I.card = t) (hle : ¬ t ≤ K.card) :
    rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfA = 0 := by
  subst t
  exact dite_eq_right hle

variable (H : rationalFaceAction hG i ν hi hν K n hn ζ hζ)

local notation "restrictQ" => H.levi.restrict
  (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
  (isClosed_oppositeUnipotent_localField i ζ)

/-- The two supports can be exchanged by the component. Only their ranks
must agree. The formula also holds when both comparison maps are zero. -/
theorem rationalAubertFaceApp_component
    (J : Finset (SimpleRoot i ν)) (B : aubertReps.{u,v} hG)
    (hB : rationalAubertSupport hG i ν hi hν J B) (hfB : B.HasFiniteLength)
    (t : ℕ) (hiA : I.card = t) (hiB : J.card = t) :
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := (hiL).isSplitSubtorus.mono
  letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  ∀ (R : LeviCompatibility (parabolic i ν K) (unipotent i ν K) bK H.outer.θ H.inner.θ)
    (_hθ : Function.Involutive H.outer.θ) (S : Transport H.outer.θ A B)
    (x : (rationalAubertFunctor.{u,v} hL (iL) ν hiL hνL).obj ((rQ).obj A)),
    (R.restrict (std K) (closedU K)
      ((rationalRankTransport.{u,v} hG i ν hi hν H.outer S t).viaIso
        (rationalAubertIsoAtRank.{u,v} hG i ν hi hν I A hA t hiA)
        (rationalAubertIsoAtRank.{u,v} hG i ν hi hν J B hB t hiB))).lin
      (SmoothRep.hom (rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfA) x) =
    rationalExteriorSign hG i ν hi hν K n hn ζ hζ H •
      SmoothRep.hom (rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ J B hB hfB)
        (((rationalRankTransport.{u,v} hL (iL) ν hiL hνL H.inner (restrictQ S) t).viaIso
          (rationalAubertFaceLeviAtRank.{u,v} hG i ν hi hν K ζ hζ I A hA hfA t hiA)
          (rationalAubertFaceLeviAtRank.{u,v} hG i ν hi hν K ζ hζ J B hB hfB t hiB)).lin x) := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  intro R hθ S x
  by_cases hle : t ≤ K.card
  · rw [faceApp_atRank.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfA t hiA hle,
        faceApp_atRank.{u,v} hG i ν hi hν K n hn ζ hζ J B hB hfB t hiB hle]
    exact R.restrict_viaIso (std K) (closedU K)
      (rationalRankTransport.{u,v} hL (iL) ν hiL hνL H.inner (restrictQ S) t)
      (rationalRankTransport.{u,v} hG i ν hi hν H.outer S t)
      (rationalAubertFaceLeviAtRank.{u,v} hG i ν hi hν K ζ hζ I A hA hfA t hiA)
      (rationalAubertFaceLeviAtRank.{u,v} hG i ν hi hν K ζ hζ J B hB hfB t hiB)
      (rationalAubertIsoAtRank.{u,v} hG i ν hi hν I A hA t hiA)
      (rationalAubertIsoAtRank.{u,v} hG i ν hi hν J B hB t hiB)
      ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t hle).app A)
      ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t hle).app B)
      (rationalExteriorSign hG i ν hi hν K n hn ζ hζ H)
      (rationalRankFaceMap_component.{u,v} hG i ν hi hν K n hn ζ hζ H R hθ S t hle) x
  · rw [faceApp_zero.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfA t hiA hle,
        faceApp_zero.{u,v} hG i ν hi hν K n hn ζ hζ J B hB hfB t hiB hle]
    exact Transport.zero_square _ _ _ x

end Langlands.Aubert.General.RationalPointFamily
