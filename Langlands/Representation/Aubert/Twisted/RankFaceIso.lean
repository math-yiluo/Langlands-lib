import Langlands.Representation.Aubert.General.RationalAubertFaceAssembly

/-! # Invertibility on a finite-length rank subcategory -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000
universe u v uI uG uV
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)
  {C : Type*} [Category* C] [Preadditive C]
  {F D : SmoothRep.{0,uG,uV} ℂ G ⥤ C} [F.Additive] [D.Additive]

/-- A natural transformation is invertible at an object if it is invertible on
its selected blocks and all remaining block inclusions vanish. -/
theorem isIso_of_selected_blocks (f : F ⟶ D) (X : SmoothRep.{0,uG,uV} ℂ G)
    (s : I → Prop) (hs : ∀ i, s i → IsIso (f.app (blockObject hP i X)))
    (hz : ∀ i, ¬ s i → blockIn hP i X = 0) : IsIso (f.app X) := by
  have hi (i : I) : IsIso (f.app (blockObject hP i X)) := by
    by_cases h : s i
    · exact hs i h
    have he : 𝟙 (blockObject hP i X) = 0 := by
      rw [← blockIn_proj hP i X, hz i h, Limits.zero_comp]
    refine ⟨⟨0, ?_, ?_⟩⟩
    · rw [Limits.comp_zero, ← F.map_id, he, F.map_zero]
    · rw [Limits.zero_comp, ← D.map_id, he, D.map_zero]
  let e := fromBlockIsos hP F D (X := X) (fun i => asIso (f.app (blockObject hP i X)))
  have h : f.app X = e.hom := by
    apply map_blockIn_ext hP F
    intro i
    unfold e
    rw [f.naturality]
    exact (in_fromBlockMaps hP F D (fun i => f.app (blockObject hP i X)) i).symm
  rw [h]
  infer_instance

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology
open SmoothRep

private theorem cancelFaceIsos {C : Type*} [Category* C] {X X' Y Y' : C}
    (a : X ≅ X') (d : Y ≅ Y') (e : X ≅ Y) (f : X' ⟶ Y')
    (he : e.hom = a.hom ≫ f ≫ d.inv) : IsIso f := by
  have h : f = a.inv ≫ e.hom ≫ d.hom := by simp [he]
  rw [h]
  infer_instance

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

/-- Finite-length representations whose irreducible subquotients have
cuspidal rank `t`. -/
def rationalFiniteRank (t : ℕ) : ObjectProperty (aubertReps.{u,v} hG) :=
  fun A => A.HasFiniteLength ∧ rationalAubertRank.{u,v} hG i ν hi hν t A

variable (hex : RationalAubertExactStatement.{u,v})
  (hs : ∀ X : aubertReps.{u,v} hG, X.IsIrreducible →
    repLength ((aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj X).representation =
    repLength ((aubertFaceTarget.{u,v} hG i ν hi hν K).obj X).representation)

include hex hs in
private theorem rankFaceMap_block (t : ℕ) (ht : t ≤ K.card) (I : Finset (SimpleRoot i ν))
    (hI : I.card = t) (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A) (hf : A.HasFiniteLength) :
    IsIso ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht).app A) := by
  subst t
  refine cancelFaceIsos (rationalAubertFaceLeviIso.{u,v} hG i ν hi hν K ζ hζ I A hA hf)
    ((rP).mapIso (rationalAubertIsoSharp.{u,v} hG i ν hi hν I hA))
    (rationalAubertFaceIso.{u,v} hG i ν hi hν K n hn ζ hζ hex hs I A hA hf) _ ?_
  change rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hf = _
  unfold rationalAubertFaceApp
  rw [dite_eq_left ht]
  rfl

include hex hs in
/-- Invertibility at a fixed rank even for objects with several cuspidal supports. -/
theorem rationalRankFaceMap_isIso (t : ℕ) (ht : t ≤ K.card) (A : aubertReps.{u,v} hG)
    (hA : rationalFiniteRank.{u,v} hG i ν hi hν t A) :
    IsIso ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht).app A) := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let hP := rationalAubertDecomposition.{u,v} hG i ν hi hν
  refine isIso_of_selected_blocks hP
    (rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht) A (fun q => q.out.card = t) ?_ ?_
  · intro q hq
    exact rankFaceMap_block.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht q.out hq _
      (blockObject_mem hP q A) (blockFunctor_preservesFiniteLength hP q A hA.1)
  · intro q hq
    exact rationalAubertSupport_hom_zero.{u,v} hG i ν hi hν q.out t hq _
      (blockObject_mem hP q A) A hA.2 (blockIn hP q A)

/-- At finite length and fixed rank the comparison is a natural isomorphism
whose forward map is the signed rank face map itself. -/
def rationalRankFaceIso (t : ℕ) (ht : t ≤ K.card) :
    (rationalFiniteRank.{u,v} hG i ν hi hν t).ι ⋙ (rQ) ⋙
      rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t ≅
    (rationalFiniteRank.{u,v} hG i ν hi hν t).ι ⋙ rationalAubertRankFunctor.{u,v} hG i ν hi hν t ⋙
      (rP) := by
  let f := rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht
  have hf (A : (rationalFiniteRank.{u,v} hG i ν hi hν t).FullSubcategory) : IsIso (f.app A.obj) :=
    rationalRankFaceMap_isIso.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht A.obj A.property
  exact NatIso.ofComponents (fun A => asIso (f.app A.obj)) (fun g => f.naturality g.hom)

end Langlands.Aubert.General.RationalPointFamily
