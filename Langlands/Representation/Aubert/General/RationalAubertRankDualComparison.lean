import Langlands.Representation.Aubert.General.RationalAubertInvolutivityReduction
import Langlands.Representation.Aubert.General.RationalSupportRank
import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # Comparing the Aubert action with its dual conjugate by rank -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
universe u v w₁ w₂ w₃

namespace Langlands.SmoothRep

variable {H : Type w₁} [Group H] [TopologicalSpace H]
  {I : Type w₃} [Fintype I] [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0,w₁,w₂} ℂ H)}

/-- Glue comparisons on strata containing the finite-length objects of their assigned components. -/
def glueFiniteLengthStrata (hP : Renard.IsCategoryDecomposition P)
    (S : I → ObjectProperty (SmoothRep.{0,w₁,w₂} ℂ H))
    (hp : ∀ i X, P i X → X.HasFiniteLength → S i X)
    (F D : SmoothRep.{0,w₁,w₂} ℂ H ⥤ SmoothRep.{0,w₁,w₂} ℂ H) [F.Additive] [D.Additive]
    (a : ∀ t, (S t).ι ⋙ F ≅ (S t).ι ⋙ D) :
    (finiteLengthProperty H).ι ⋙ F ≅ (finiteLengthProperty H).ι ⋙ D := by
  let Q := finiteLengthProperty.{w₁,w₂} H
  let B (X : Q.FullSubcategory) (i : I) : (S i).FullSubcategory :=
    ⟨blockObject hP i X.obj, hp i _ (blockObject_mem hP i X.obj)
      (blockFunctor_preservesFiniteLength hP i X.obj X.property)⟩
  refine glueBlockIsos hP F D Q (fun X i => (a i).app (B X i)) ?_
  intro X Y f i
  exact (a i).hom.naturality (ObjectProperty.homMk (X := B X i) (Y := B Y i)
    ((blockFunctor hP i).map f.hom))

variable [IsTopologicalGroup H]

private theorem dual_additive :
    (contragredientFunctor.{0,w₁,w₂} (R := ℂ) (G := H)).Additive where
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

/-- Compare a finite-length action and its conjugate by the smooth dual, by
extending the formulas for the two functors to smooth representations. -/
def glueDualConjugate (hP : Renard.IsCategoryDecomposition P)
    (S : I → ObjectProperty (SmoothRep.{0,w₁,w₂} ℂ H))
    (hs : ∀ t, S t ≤ finiteLengthProperty H)
    (hp : ∀ i X, P i X → X.HasFiniteLength → S i X)
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{w₁,w₂} H)
    (F : SmoothRep.{0,w₁,w₂} ℂ H ⥤ SmoothRep.{0,w₁,w₂} ℂ H) [F.Additive]
    (hF : PreservesFiniteLength F)
    (a : ∀ t, ObjectProperty.ιOfLE (hs t) ⋙ finiteLengthAction F hF ≅
      ObjectProperty.ιOfLE (hs t) ⋙ (finiteLengthContragredient hc).rightOp ⋙
        (finiteLengthAction F hF).op ⋙ finiteLengthContragredient hc) :
    finiteLengthAction F hF ≅ (finiteLengthContragredient hc).rightOp ⋙
      (finiteLengthAction F hF).op ⋙ finiteLengthContragredient hc := by
  let Q := finiteLengthProperty.{w₁,w₂} H
  let D := contragredientFunctor.{0,w₁,w₂} (R := ℂ) (G := H)
  have : D.Additive := dual_additive
  let b : Q.ι ⋙ F ≅ Q.ι ⋙ D.rightOp ⋙ F.op ⋙ D :=
    glueFiniteLengthStrata hP S hp F (D.rightOp ⋙ F.op ⋙ D)
      (fun t => Functor.isoWhiskerRight (a t) Q.ι)
  exact (Q.fullyFaithfulι.whiskeringRight _).preimageIso b

end Langlands.SmoothRep

namespace Langlands.Aubert.General

/-- Cancel the outer contragredient by its counit. -/
def commutationOfDualConjugate {C : Type w₁} [Category.{w₂} C]
    (A : C ⥤ C) (e : C ≌ Cᵒᵖ) (c : A ≅ e.functor ⋙ A.op ⋙ e.inverse) :
    e.inverse ⋙ A ≅ A.op ⋙ e.inverse :=
  Functor.isoWhiskerLeft e.inverse c ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _

namespace RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
  [LinearOrder (aubertRoots hG i ν)]

/-- Assemble the rank comparisons with the dual conjugate of the connected
Aubert action. The input compares functors into the full finite-length category. -/
def rationalAubertIsoDualConjugateOfRanks :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let Q := finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)
    let A := rationalAubertAction.{u,v} hG i ν hi hν
    let e := rationalFiniteLengthContragredientEquivalence.{u,max (u+1) v} hG
    let S := rationalFiniteRank.{u,v} hG i ν hi hν
    let j := fun t => ObjectProperty.ιOfLE (show S t ≤ Q from fun _ h => h.1)
    (∀ I : Finset (aubertRoots hG i ν), j I.card ⋙ A ≅ j I.card ⋙ e.functor ⋙ A.op ⋙ e.inverse) →
      (A ≅ e.functor ⋙ A.op ⋙ e.inverse) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  exact fun a => glueDualConjugate (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (fun q => rationalFiniteRank.{u,v} hG i ν hi hν q.out.card)
    (fun _ _ hx => hx.1)
    (fun q X hX hf => ⟨hf, rationalAubertSupport_rank hG i ν hi hν q.out X hX⟩)
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k G hG)
    (rationalAubertFunctor.{u,v} hG i ν hi hν)
    (rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν)
    (fun q => a q.out)

/-- It suffices to compare the two covariant actions on every finite-length rank.
The isomorphisms may be chosen independently for the different ranks. -/
theorem rationalAubertContragredientNaturalCommutation_of_rankComparison
    (h : ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k]
      (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
      (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
      (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
      (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
      [LinearOrder (aubertRoots hG i ν)] (I : Finset (aubertRoots hG i ν)),
      haveI := hG.isAffineHom
      letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
      let Q := finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)
      let A := rationalAubertAction.{u,v} hG i ν hi hν
      let e := rationalFiniteLengthContragredientEquivalence.{u,max (u+1) v} hG
      let S := rationalFiniteRank.{u,v} hG i ν hi hν I.card
      let j := ObjectProperty.ιOfLE (show S ≤ Q from fun _ h => h.1)
      Nonempty (j ⋙ A ≅ j ⋙ e.functor ⋙ A.op ⋙ e.inverse)) :
    RationalAubertContragredientNaturalCommutationStatement.{u,v} := by
  intro k _ _ _ _ G hG T i ν hi hν _
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  let A := rationalAubertAction.{u,v} hG i ν hi hν
  let e := rationalFiniteLengthContragredientEquivalence.{u,max (u+1) v} hG
  let c := rationalAubertIsoDualConjugateOfRanks.{u,v} hG i ν hi hν
    (fun I => (h k G hG T i ν hi hν I).some)
  exact (nonempty_finiteLengthContragredient_comp_iso_iff
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k G hG) _
    (rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν)).mp
      ⟨commutationOfDualConjugate A e c⟩

end RationalPointFamily
end Langlands.Aubert.General
