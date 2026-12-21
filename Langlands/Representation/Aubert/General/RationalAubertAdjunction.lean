import Langlands.Representation.Aubert.General.BlockAdjunction
import Langlands.Representation.Aubert.General.RationalAubertOrthogonal
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient

/-! # Right self-adjunction of the dual of the finite-length Aubert action -/

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped Classical
universe uG uI uV

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)

  [IsTopologicalGroup G]

private theorem additiveContragredient :
    (contragredientFunctor.{0,uG,uV} (R := ℂ) (G := G)).Additive where
  map_add := by
    intro X Y f g
    apply hom_ext'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_add φ.val (hom f.unop x) (hom g.unop x)

/-- Pass from comparisons on support components to a right self-adjunction
of the smooth dual of an action on finite-length representations. -/
def finiteLengthDualAdjunction
    (F : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uG,uV} ℂ G) [F.Additive]
    (hF : PreservesFiniteLength F) (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG,uV} G)
    (R : ℕ → SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uG,uV} ℂ G) (n : I → ℕ)
    (c : ∀ i, (P i).ι ⋙ F ≅ (P i).ι ⋙ R (n i))
    (a : ∀ t, ((R t).op ⋙ contragredientFunctor).rightOp ⊣ (R t).op ⋙ contragredientFunctor)
    (hz : ∀ (i j : I), n i ≠ n j → ∀ X Y, P i X → P j Y → X.HasFiniteLength →
      Subsingleton (X ⟶ ((R (n j)).obj Y).contragredient)) :
    let H := (finiteLengthAction F hF).op ⋙ finiteLengthContragredient hc
    H.rightOp ⊣ H := by
  let V := contragredientFunctor.{0,uG,uV} (R := ℂ) (G := G)
  let : V.Additive := additiveContragredient
  let B (j : I) (X : SmoothRep.{0,uG,uV} ℂ G) : (P j).FullSubcategory :=
    ⟨blockObject hP j X, blockObject_mem hP j X⟩
  refine blockAdjunction hP (F.op ⋙ V) (fun t => (R t).op ⋙ V) n
    (fun j X => V.mapIso ((c j).app (B j X)).symm.op) a
    (finiteLengthProperty.{uG,uV} G) ?_ ?_ (fun X => hc _ (hF X.obj X.property))
  · intro X Y i j hne
    exact hz i j hne _ _ (blockObject_mem hP i X.obj) (blockObject_mem hP j Y.obj)
      (blockFunctor_preservesFiniteLength hP i X.obj X.property)
  · intro j X Y f
    let g : B j X ⟶ B j Y := ObjectProperty.homMk ((blockFunctor hP j).map f)
    change V.map (F.map g.hom).op ≫ V.map ((c j).inv.app (B j X)).op =
      V.map ((c j).inv.app (B j Y)).op ≫ V.map ((R (n j)).map g.hom).op
    rw [← V.map_comp, ← V.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun z => V.map (Quiver.Hom.op z)) ((c j).inv.naturality g).symm

end Langlands.SmoothRep

universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi

variable [LinearOrder (aubertRoots hG i ν)]

/-- The adjunction on the full finite-length category, assembled from the
terminal adjunctions at the different support sizes. -/
def rationalAubertDualAdjunction :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let H := (rationalAubertAction.{u,v} hG i ν hi hν).op ⋙
      rationalFiniteLengthContragredient.{u,max (u+1) v} hG
    H.rightOp ⊣ H := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  refine SmoothRep.finiteLengthDualAdjunction (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (rationalAubertFunctor.{u,v} hG i ν hi hν)
    (rationalAubertFunctor_preservesFiniteLength hG i ν hi hν)
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k G hG)
    (rationalAubertRankFunctor.{u,v} hG i ν hi hν) (fun q => q.out.card) ?_
    (rationalAubertRankAdjunction.{u,v} hG i ν hi hν) ?_
  · intro q
    rw [← sharpFunctor_eq_rank]
    exact rationalAubertSupportIso hG i ν hi hν q.out
  · intro p q hne X Y hX hY hfin
    exact rationalAubertRankDual_orthogonal.{u,v} hG i ν hi hν (I := p.out) (J := q.out)
      hne X Y hX hY hfin

theorem rationalAubertAdjunction :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let H := (rationalAubertAction.{u,v} hG i ν hi hν).op ⋙
      rationalFiniteLengthContragredient.{u,max (u+1) v} hG
    Nonempty (H.rightOp ⊣ H) :=
  ⟨rationalAubertDualAdjunction.{u,v} hG i ν hi hν⟩

end Langlands.Aubert.General.RationalPointFamily
