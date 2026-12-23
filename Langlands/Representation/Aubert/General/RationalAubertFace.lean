import Langlands.Representation.Aubert.General.RationalSupportRank
import Langlands.Representation.Aubert.General.RationalRankFace
import Langlands.Representation.Aubert.General.RationalOppositeJacquetRank

/-! # The Aubert face map on a finite-length support category -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v uV
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology

private theorem faceSurjective {B : Type u} [Group B] [TopologicalSpace B]
    {X Y X' Y' : SmoothRep.{0,u,uV} ℂ B} (e : X ≅ X') (d : Y ≅ Y')
    (f : X' ⟶ Y') (hf : Function.Surjective (SmoothRep.hom f)) :
    Function.Surjective (SmoothRep.hom (e.hom ≫ f ≫ d.inv)) := by
  intro y
  obtain ⟨x, hx⟩ := hf (SmoothRep.hom d.hom y)
  refine ⟨SmoothRep.hom e.inv x, ?_⟩
  have h₁ := congrArg (fun g => SmoothRep.hom g x) e.inv_hom_id
  have h₂ := congrArg (fun g => SmoothRep.hom g y) d.hom_inv_id
  change SmoothRep.hom e.hom (SmoothRep.hom e.inv x) = x at h₁
  change SmoothRep.hom d.inv (SmoothRep.hom d.hom y) = y at h₂
  change SmoothRep.hom d.inv (SmoothRep.hom f (SmoothRep.hom e.hom
    (SmoothRep.hom e.inv x))) = y
  rw [h₁, hx, h₂]

private theorem faceNatural {C : Type*} [Category* C]
    {X Y X' Y' U V U' V' : C}
    (e : X ≅ X') (d : Y ≅ Y') (e' : U ≅ U') (d' : V ≅ V')
    (f : X' ⟶ Y') (g : U' ⟶ V') (a : X ⟶ U) (b : Y ⟶ V)
    (a' : X' ⟶ U') (b' : Y' ⟶ V')
    (he : a ≫ e'.hom = e.hom ≫ a') (hd : b ≫ d'.hom = d.hom ≫ b')
    (hf : a' ≫ g = f ≫ b') :
    a ≫ (e'.hom ≫ g ≫ d'.inv) = (e.hom ≫ f ≫ d.inv) ≫ b := by
  rw [← Category.assoc, he, Category.assoc, ← Category.assoc a', hf]
  have hi : b' ≫ d'.inv = d.inv ≫ b := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc, hi]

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
local notation "rP" => coarseJacquet (std K) (closedU K) bK
local notation "rQ" => coarseJacquet
  (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
  (isClosed_oppositeUnipotent_localField i ζ) bK
local notation "DG" => rationalAubertFunctor hG i ν hi hν
local notation "DL" => rationalAubertFunctor hL (iL) ν hiL hνL

variable (I : Finset (SimpleRoot i ν))

/-- The opposite Jacquet module lies in the Levi rank subcategory. -/
def rationalAubertFaceLeviIso (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A) (hfl : A.HasFiniteLength) :
    (DL).obj ((rQ).obj A) ≅
      (rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL I.card).obj ((rQ).obj A) := by
  have hr := rationalAubertSupport_rank.{u,v} hG i ν hi hν I A hA
  have hQr := (rationalOppositeJacquet_rank.{u,v} hG i ν hi hν K ζ hζ I.card A hr hfl).2
  exact (rationalAubertRankIso.{u,v} hL (iL) ν hiL hνL I.card).app ⟨(rQ).obj A, hQr⟩

/-- The comparison from the dual of opposite restriction to standard restriction of
    the dual, on a fixed finite-length support category. -/
def rationalAubertFaceApp (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A) (hfl : A.HasFiniteLength) :
    (DL).obj ((rQ).obj A) ⟶ (rP).obj ((DG).obj A) :=
  if ht : I.card ≤ K.card then
    (rationalAubertFaceLeviIso.{u,v} hG i ν hi hν K ζ hζ I A hA hfl).hom ≫
      (rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ I.card ht).app A ≫
        (rP).map (rationalAubertIsoSharp.{u,v} hG i ν hi hν I hA).inv
  else 0

/-- The face comparison is onto even if the support rank exceeds the number of
    Levi roots, in which case the standard restriction vanishes. -/
theorem rationalAubertFaceApp_surjective (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A) (hfl : A.HasFiniteLength) :
    Function.Surjective (SmoothRep.hom
      (rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfl)) := by
  have htG := rationalAubertRankFunctor_finite_rank.{u,v} hG i ν hi hν I A hA hfl
  have htP := (rationalStandardJacquet_rank.{u,v} hG i ν hi hν K I.card
    ((rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj A) htG.2 htG.1).2
  let d := (rP).mapIso (rationalAubertIsoSharp.{u,v} hG i ν hi hν I hA)
  unfold rationalAubertFaceApp
  split
  · next ht =>
    exact faceSurjective (rationalAubertFaceLeviIso.{u,v} hG i ν hi hν K ζ hζ I A hA hfl)
      d _ (rationalRankFaceMap_surjective.{u,v} hG i ν hi hν K n hn ζ hζ I ht A hA htP)
  · next ht =>
    have hc : Nat.card (SimpleRoot (iL) ν) = K.card := by
      let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
      let := (hiL).isSplitSubtorus.mono
      let := simpleRelativeRootFintype (iL) (relativeRootSystem k _ hL T (iL) hiL)
        (hiL).isSplitSubtorus.1 ν
      have he := congrArg Finset.card (associatedFace_image hG i ν hi hν K)
      rw [card_map, card_univ, card_associatedSubset] at he
      rw [Nat.card_eq_fintype_card, he]
    have hz := rationalAubertRank_zero_of_lt.{u,v} hL (iL) ν hiL hνL I.card _ htP
      (hc ▸ Nat.lt_of_not_le ht)
    have hs := faceSurjective (Iso.refl ((DL).obj ((rQ).obj A))) d 0
      (fun y => ⟨0, @Subsingleton.elim _ hz _ y⟩)
    rw [Limits.zero_comp, Limits.comp_zero] at hs
    exact hs

set_option maxHeartbeats 3000000 in
theorem rationalAubertFaceApp_natural {A B : aubertReps.{u,v} hG}
    (hA : rationalAubertSupport hG i ν hi hν I A) (hfA : A.HasFiniteLength)
    (hB : rationalAubertSupport hG i ν hi hν I B) (hfB : B.HasFiniteLength)
    (f : A ⟶ B) :
    (DL).map ((rQ).map f) ≫
        rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I B hB hfB =
      rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfA ≫
        (rP).map ((DG).map f) := by
  unfold rationalAubertFaceApp
  by_cases ht : I.card ≤ K.card
  · rw [dite_eq_left ht, dite_eq_left ht]
    let m := rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ I.card ht
    have hQA := (rationalOppositeJacquet_rank.{u,v} hG i ν hi hν K ζ hζ I.card A
      (rationalAubertSupport_rank.{u,v} hG i ν hi hν I A hA) hfA).2
    have hQB := (rationalOppositeJacquet_rank.{u,v} hG i ν hi hν K ζ hζ I.card B
      (rationalAubertSupport_rank.{u,v} hG i ν hi hν I B hB) hfB).2
    have he := (rationalAubertRankIso.{u,v} hL (iL) ν hiL hνL I.card).hom.naturality
      (X := ⟨(rQ).obj A, hQA⟩) (Y := ⟨(rQ).obj B, hQB⟩)
      (ObjectProperty.homMk ((rQ).map f))
    let D := rationalAubertFunctor.{u,v} hG i ν hi hν
    let T₀ := rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card
    let eA : D.obj A ≅ T₀.obj A := rationalAubertIsoSharp.{u,v} hG i ν hi hν I hA
    let eB : D.obj B ≅ T₀.obj B := rationalAubertIsoSharp.{u,v} hG i ν hi hν I hB
    have hd : D.map f ≫ eB.hom = eA.hom ≫ T₀.map f :=
      rationalAubertIsoSharp_natural.{u,v} hG i ν hi hν I hA hB f
    have hd' := congrArg (rP).map hd
    rw [Functor.map_comp, Functor.map_comp] at hd'
    let a := (DL).map ((rQ).map f)
    let b := (rP).map (D.map f)
    have h := faceNatural (rationalAubertFaceLeviIso.{u,v} hG i ν hi hν K ζ hζ I A hA hfA)
      ((rP).mapIso eA) (rationalAubertFaceLeviIso.{u,v} hG i ν hi hν K ζ hζ I B hB hfB)
      ((rP).mapIso eB) (m.app A) (m.app B) a b _ _ he hd' (m.naturality f)
    exact h
  · rw [dite_eq_right ht, dite_eq_right ht, Limits.comp_zero, Limits.zero_comp]

end Langlands.Aubert.General.RationalPointFamily
