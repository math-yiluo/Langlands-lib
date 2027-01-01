import Langlands.Representation.Aubert.General.BlockComparison
import Langlands.Representation.Aubert.General.RationalSupportRank
import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # Restriction of natural transformations to finite-length ranks -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
universe u v w z w₁ w₂ w₃

namespace Langlands.SmoothRep

variable {H : Type w₁} [Group H] [TopologicalSpace H]
  {I : Type w₃} [Fintype I] [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0,w₁,w₂} ℂ H)}
  {Z : Type w} [Category.{z} Z] [Preadditive Z]


/-- Restrict natural transformations to strata that group the support blocks
by a numerical index. The vanishing hypothesis excludes maps from a block
to an object of another stratum. -/
def finiteLengthRestrictionEquiv (hP : Renard.IsCategoryDecomposition P)
    (S : ℕ → ObjectProperty (SmoothRep.{0,w₁,w₂} ℂ H))
    (hs : ∀ t, S t ≤ finiteLengthProperty.{w₁,w₂} H)
    (p : I → ℕ) (hp : ∀ i X, P i X → X.HasFiniteLength → S (p i) X)
    (hz : ∀ i t, p i ≠ t → ∀ Y, P i Y → ∀ X, S t X → ∀ f : Y ⟶ X, f = 0)
    (F D : (finiteLengthProperty.{w₁,w₂} H).FullSubcategory ⥤ Z) [F.Additive] [D.Additive] :
    (F ⟶ D) ≃ (∀ t, ObjectProperty.ιOfLE (hs t) ⋙ F ⟶ ObjectProperty.ιOfLE (hs t) ⋙ D) := by
  let Q := finiteLengthProperty.{w₁,w₂} H
  let j := fun t => ObjectProperty.ιOfLE (hs t)
  let B (i : I) : Q.FullSubcategory ⥤ (S (p i)).FullSubcategory :=
    (S (p i)).lift (Q.ι ⋙ blockFunctor hP i) (fun X => hp i _ (blockObject_mem hP i X.obj)
      (blockFunctor_preservesFiniteLength hP i X.obj X.property))
  let U (i : I) : B i ⋙ j (p i) ⟶ 𝟭 Q.FullSubcategory :=
    { app X := ObjectProperty.homMk (blockIn hP i X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (blockIn_natural hP i f.hom) }
  let V (i : I) : 𝟭 Q.FullSubcategory ⟶ B i ⋙ j (p i) :=
    { app X := ObjectProperty.homMk (blockProj hP i X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (blockProj_natural hP i f.hom).symm }
  have sum (X : Q.FullSubcategory) : ∑ i, (V i).app X ≫ (U i).app X = 𝟙 X := by
    apply Q.ι.map_injective
    rw [Functor.map_sum]
    exact sum_blockProj_in hP X.obj
  let extend (a : ∀ t, j t ⋙ F ⟶ j t ⋙ D) : F ⟶ D :=
    { app X := ∑ i, F.map ((V i).app X) ≫ (a (p i)).app ((B i).obj X) ≫ D.map ((U i).app X)
      naturality := by
        intro X Y f
        rw [Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := (a (p i)).naturality ((B i).map f)
        simp only [Functor.comp_map] at h
        have hu := (U i).naturality f
        have hv := (V i).naturality f
        simp only [Functor.comp_map, Functor.id_map] at hu hv
        rw [← Category.assoc, ← F.map_comp, hv, F.map_comp, Category.assoc,
          ← Category.assoc (F.map ((j (p i)).map ((B i).map f))), h,
          Category.assoc, ← D.map_comp, hu, D.map_comp,
          Category.assoc, Category.assoc] }
  have eq (a : ∀ t, j t ⋙ F ⟶ j t ⋙ D) (X : Q.FullSubcategory) (f : F.obj X ⟶ D.obj X)
      (h : ∀ i, F.map ((U i).app X) ≫ f = (a (p i)).app ((B i).obj X) ≫ D.map ((U i).app X)) :
      (extend a).app X = f := by
    have e : ∑ i, F.map ((V i).app X) ≫ F.map ((U i).app X) = 𝟙 (F.obj X) := by
      simpa only [Functor.map_sum, Functor.map_comp, F.map_id X] using congrArg F.map (sum X)
    change (∑ i, F.map ((V i).app X) ≫ (a (p i)).app ((B i).obj X) ≫ D.map ((U i).app X)) = f
    conv => rhs; rw [← Category.id_comp f, ← e, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, h i]
  refine ⟨fun a t => Functor.whiskerLeft (j t) a, extend, ?_, ?_⟩
  · intro a
    apply NatTrans.ext
    funext X
    exact eq (fun t => Functor.whiskerLeft (j t) a) X (a.app X) fun i =>
      a.naturality ((U i).app X)
  · intro a
    funext t
    apply NatTrans.ext
    funext X
    apply eq a ((j t).obj X)
    intro i
    by_cases e : p i = t
    · subst t
      exact (a (p i)).naturality (ObjectProperty.homMk (X := (B i).obj ((j (p i)).obj X))
        (Y := X) (blockIn hP i X.obj))
    · have hu : (U i).app ((j t).obj X) = 0 := ObjectProperty.hom_ext _
        (hz i t e _ (blockObject_mem hP i X.obj) X.obj X.property (blockIn hP i X.obj))
      rw [hu, F.map_zero, D.map_zero, Limits.zero_comp, Limits.comp_zero]

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {Z : Type w} [Category.{z} Z] [Preadditive Z]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

variable (F D : (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).FullSubcategory ⥤ Z)
  [F.Additive] [D.Additive]

private theorem rank_le_finite (t : ℕ) : rationalFiniteRank.{u,v} hG i ν hi hν t ≤
    finiteLengthProperty (RationalPoint k G.X) := fun _ h => h.1

local notation "J" t:max => ObjectProperty.ιOfLE (rank_le_finite hG i ν hi hν t)

/-- A natural transformation of additive functors on finite-length representations
is equivalently a family of natural transformations on all ranks. -/
def rationalRankRestrictionEquiv : (F ⟶ D) ≃ (∀ t : ℕ, J t ⋙ F ⟶ J t ⋙ D) := by
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  exact finiteLengthRestrictionEquiv (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (rationalFiniteRank.{u,v} hG i ν hi hν) (fun _ _ h => h.1) (fun q => q.out.card)
    (fun q X hX hf => ⟨hf, rationalAubertSupport_rank hG i ν hi hν q.out X hX⟩)
    (fun q t h Y hY X hX => rationalAubertSupport_hom_zero hG i ν hi hν q.out t h Y hY X hX.2)
    F D

/-- Restriction to ranks detects equality of transformations. -/
theorem rationalRankNatTrans_ext {f g : F ⟶ D}
    (h : ∀ t : ℕ, Functor.whiskerLeft (J t) f = Functor.whiskerLeft (J t) g) : f = g :=
  (rationalRankRestrictionEquiv hG i ν hi hν F D).injective (funext h)

/-- Glue natural isomorphisms on the rank subcategories into one on finite length. -/
def rationalGlueRankIsos (a : ∀ t : ℕ, J t ⋙ F ≅ J t ⋙ D) : F ≅ D := by
  let e := rationalRankRestrictionEquiv hG i ν hi hν F D
  let e' := rationalRankRestrictionEquiv hG i ν hi hν D F
  let f := e.symm (fun t => (a t).hom)
  let g := e'.symm (fun t => (a t).inv)
  have hf (t : ℕ) : Functor.whiskerLeft (J t) f = (a t).hom :=
    congrFun (e.apply_symm_apply (fun t => (a t).hom)) t
  have hg (t : ℕ) : Functor.whiskerLeft (J t) g = (a t).inv :=
    congrFun (e'.apply_symm_apply (fun t => (a t).inv)) t
  refine ⟨f, g, ?_, ?_⟩
  · apply rationalRankNatTrans_ext hG i ν hi hν F F
    intro t
    change Functor.whiskerLeft (J t) f ≫ Functor.whiskerLeft (J t) g = 𝟙 (J t ⋙ F)
    rw [hf, hg, Iso.hom_inv_id]
  · apply rationalRankNatTrans_ext hG i ν hi hν D D
    intro t
    change Functor.whiskerLeft (J t) g ≫ Functor.whiskerLeft (J t) f = 𝟙 (J t ⋙ D)
    rw [hf, hg, Iso.inv_hom_id]

/-- The glued comparison recovers the specified comparison on every rank. -/
theorem rationalGlueRankIsos_restrict (a : ∀ t : ℕ, J t ⋙ F ≅ J t ⋙ D) (t : ℕ) :
    Functor.isoWhiskerLeft (J t) (rationalGlueRankIsos hG i ν hi hν F D a) = a t := by
  apply Iso.ext
  exact congrFun ((rationalRankRestrictionEquiv hG i ν hi hν F D).apply_symm_apply
    (fun t => (a t).hom)) t

end Langlands.Aubert.General.RationalPointFamily
