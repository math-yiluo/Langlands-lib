import Langlands.Representation.Aubert.Twisted.RankFaceIso
import Langlands.Representation.Aubert.Twisted.DirectMate
import Langlands.Representation.Aubert.General.RationalAubertEquivalence
import Langlands.Representation.Aubert.General.RationalSupportRank
import Langlands.Representation.Aubert.General.RationalJacquetRank

/-! # Aubert equivalence on the finite-length fixed-rank subcategory -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
universe u v
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.Aubert.Twisted

/-- Restrict an autoequivalence to an isomorphism-closed property that it reflects,
allowing an isomorphic model of its action on that property. -/
theorem onProperty_equivalence {C : Type*} [Category* C] (F D : C ⥤ C) (P S : ObjectProperty C)
    (hp : ∀ X, P X → P (F.obj X)) (hd : ∀ X, S X → S (D.obj X))
    [(onProperty F P hp).IsEquivalence] (hs : S ≤ P)
    (hi : ∀ {X Y : C}, (X ≅ Y) → S X → S Y) (hr : ∀ X, P X → S (F.obj X) → S X)
    (e : S.ι ⋙ F ≅ S.ι ⋙ D) : (onProperty D S hd).IsEquivalence := by
  let H := onProperty F P hp
  let c : ObjectProperty.ιOfLE hs ⋙ H ⋙ P.ι ≅ S.ι ⋙ D := e
  have : (S.ι ⋙ D).Full := Functor.Full.of_iso c
  have : (S.ι ⋙ D).Faithful := Functor.Faithful.of_iso c
  have : (onProperty D S hd).EssSurj := by
    constructor
    intro Y
    let Z : P.FullSubcategory := ⟨Y.obj, hs _ Y.property⟩
    let W := H.objPreimage Z
    let a : F.obj W.obj ≅ Y.obj := P.ι.mapIso (H.objObjPreimageIso Z)
    let X : S.FullSubcategory := ⟨W.obj, hr _ W.property (hi a.symm Y.property)⟩
    refine ⟨X, ⟨S.ι.preimageIso ?_⟩⟩
    exact (e.app X).symm ≪≫ a
  exact {}

end Langlands.Aubert.Twisted

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology
open SmoothRep
open Twisted

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
local notation "roots" => relativeRootSystem k G hG T i hi

/-- Objects of distinct ranks have no nonzero intertwiners. -/
theorem rationalAubertRank_hom_zero {r t : ℕ} (hrt : r ≠ t) {X Y : aubertReps.{u,v} hG}
    (hX : rationalAubertRank hG i ν hi hν r X) (hY : rationalAubertRank hG i ν hi hν t Y)
    (f : X ⟶ Y) : f = 0 := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let hP := rationalAubertDecomposition.{u,v} hG i ν hi hν
  refine map_blockIn_ext hP (𝟭 _) (X := X) ?_
  intro q
  change blockIn hP q X ≫ f = blockIn hP q X ≫ 0
  rw [Limits.comp_zero]
  by_cases h : q.out.card = r
  · exact rationalAubertSupport_hom_zero hG i ν hi hν q.out t (h.symm ▸ hrt : q.out.card ≠ t)
      _ (blockObject_mem hP q X) _ hY _
  have hz := rationalAubertSupport_hom_zero hG i ν hi hν q.out r h _ (blockObject_mem hP q X)
    X hX (blockIn hP q X)
  rw [hz, Limits.zero_comp]

variable [IsAffineHom G.X.hom]

private theorem rank_map_of_blocks (t : ℕ) (X : aubertReps.{u,v} hG) (hf : X.HasFiniteLength)
    (F : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hG) [F.Additive]
    (ha : ∀ I : Finset (SimpleRoot i ν), I.card = t → ∀ Y : aubertReps.{u,v} hG,
      Y.HasFiniteLength → rationalAubertSupport hG i ν hi hν I Y →
        rationalAubertRank hG i ν hi hν t (F.obj Y))
    (hz : ∀ I : Finset (SimpleRoot i ν), I.card ≠ t → ∀ Y : aubertReps.{u,v} hG,
      Y.HasFiniteLength → rationalAubertSupport hG i ν hi hν I Y → ∀ f : Y ⟶ X, f = 0) :
    rationalAubertRank hG i ν hi hν t (F.obj X) := by
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let hP := rationalAubertDecomposition.{u,v} hG i ν hi hν
  intro π hπ hπX
  obtain ⟨q, hq⟩ := exists_isSubquotient_of_jointlyInjective
    (fun q => F.map (blockProj hP q X)) (map_blockProj_jointlyInjective hP F X) hπ hπX
  have hfq := blockFunctor_preservesFiniteLength hP q X hf
  have hs := blockObject_mem hP q X
  by_cases h : q.out.card = t
  · exact ha q.out h _ hfq hs π hπ hq
  have hzero : blockIn hP q X = 0 := hz q.out h (blockObject hP q X) hfq hs _
  have hid : 𝟙 (F.obj (blockObject hP q X)) = 0 := by
    rw [← F.map_id, ← blockIn_proj hP q X, hzero, Limits.zero_comp, F.map_zero]
  exact (not_isSubquotient_of_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr hid) hπ hq).elim

/-- For finite-length representations it suffices to test incoming maps from
finite-length representations of other ranks. -/
theorem rationalFiniteRank_of_hom_zero (t : ℕ) (X : aubertReps.{u,v} hG) (hf : X.HasFiniteLength)
    (hz : ∀ r : ℕ, r ≠ t → ∀ Y : aubertReps.{u,v} hG,
      rationalFiniteRank hG i ν hi hν r Y → ∀ f : Y ⟶ X, f = 0) :
    rationalFiniteRank hG i ν hi hν t X := by
  refine ⟨hf, rank_map_of_blocks hG i ν hi hν t X hf (𝟭 _) ?_ ?_⟩
  · intro I h Y _ hy
    subst t
    exact rationalAubertSupport_rank hG i ν hi hν I Y hy
  · intro I h Y fy hy
    exact hz I.card h Y ⟨fy, rationalAubertSupport_rank hG i ν hi hν I Y hy⟩

theorem rationalFiniteRank_of_iso (t : ℕ) {X Y : aubertReps.{u,v} hG} (e : X ≅ Y)
    (hX : rationalFiniteRank hG i ν hi hν t X) : rationalFiniteRank hG i ν hi hν t Y := by
  refine rationalFiniteRank_of_hom_zero hG i ν hi hν t Y (hasFiniteLength_of_iso e hX.1) ?_
  intro r h Z hZ f
  have hz := rationalAubertRank_hom_zero hG i ν hi hν h hZ.2 hX.2 (f ≫ e.inv)
  simpa using congrArg (fun a => a ≫ e.hom) hz

variable [LinearOrder (SimpleRoot i ν)]

/-- The usual Aubert functor preserves rank on finite-length objects. -/
theorem rationalAubertFunctor_finiteRank (t : ℕ) (X : aubertReps.{u,v} hG)
    (hX : rationalFiniteRank hG i ν hi hν t X) :
    rationalFiniteRank hG i ν hi hν t ((rationalAubertFunctor.{u,v} hG i ν hi hν).obj X) := by
  refine ⟨rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν _ hX.1,
    rank_map_of_blocks hG i ν hi hν t X hX.1 _ ?_ ?_⟩
  · intro I h Y fy hy
    subst t
    exact (rationalFiniteRank_of_iso.{u,v} hG i ν hi hν I.card
      (rationalAubertIsoSharp.{u,v} hG i ν hi hν I hy).symm
      (rationalAubertRankFunctor_finite_rank.{u,v} hG i ν hi hν I Y hy fy)).2
  · intro I h Y _ hy
    exact rationalAubertSupport_hom_zero hG i ν hi hν I t h Y hy X hX.2

/-- The rank terminal functor acts on the finite-length rank subcategory. -/
theorem rationalRankFunctor_finiteRank (t : ℕ) (X : aubertReps.{u,v} hG)
    (hX : rationalFiniteRank hG i ν hi hν t X) :
    rationalFiniteRank hG i ν hi hν t ((rationalAubertRankFunctor.{u,v} hG i ν hi hν t).obj X) :=
  rationalFiniteRank_of_iso.{u,v} hG i ν hi hν t
    ((rationalAubertRankIso.{u,v} hG i ν hi hν t).app ⟨X, hX.2⟩)
    (rationalAubertFunctor_finiteRank.{u,v} hG i ν hi hν t X hX)

/-- The action on the finite-length subcategory of fixed rank. -/
abbrev rationalRankAction (t : ℕ) :=
  onProperty (rationalAubertRankFunctor.{u,v} hG i ν hi hν t)
    (rationalFiniteRank.{u,v} hG i ν hi hν t) (rationalRankFunctor_finiteRank.{u,v} hG i ν hi hν t)

/-- Under rational exactness this action is an equivalence. -/
theorem rationalRankAction_isEquivalence (hex : RationalAubertExactStatement.{u,v}) (t : ℕ) :
    (rationalRankAction.{u,v} hG i ν hi hν t).IsEquivalence := by
  let P := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
  let S := rationalFiniteRank.{u,v} hG i ν hi hν t
  let F := rationalAubertFunctor.{u,v} hG i ν hi hν
  let hF := rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν
  let H := onProperty F P hF
  have : H.IsEquivalence := rationalAubertAction_isEquivalence.{u,v} hG i ν hi hν hex
  have hs : S ≤ rationalAubertRank.{u,v} hG i ν hi hν t := fun _ h => h.2
  refine onProperty_equivalence F (rationalAubertRankFunctor.{u,v} hG i ν hi hν t) P S hF
    (rationalRankFunctor_finiteRank.{u,v} hG i ν hi hν t) (fun _ h => h.1)
    (rationalFiniteRank_of_iso.{u,v} hG i ν hi hν t) ?_
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hs)
      (rationalAubertRankIso.{u,v} hG i ν hi hν t))
  intro X hf hx
  refine rationalFiniteRank_of_hom_zero hG i ν hi hν t X hf ?_
  intro r h Y hy f
  have h0 := rationalAubertRank_hom_zero hG i ν hi hν h
    (rationalAubertFunctor_finiteRank.{u,v} hG i ν hi hν r Y hy).2 hx.2 (F.map f)
  let A : P.FullSubcategory := ⟨Y, hy.1⟩
  let B : P.FullSubcategory := ⟨X, hf⟩
  have he : (ObjectProperty.homMk f : A ⟶ B) = ObjectProperty.homMk 0 :=
    H.map_injective (P.ι.map_injective (h0.trans (F.map_zero Y X).symm))
  exact congrArg P.ι.map he

end Langlands.Aubert.General.RationalPointFamily
