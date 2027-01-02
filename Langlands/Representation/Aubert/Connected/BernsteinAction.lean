import Langlands.Representation.Aubert.Connected.BernsteinConcentration
import Langlands.Representation.Aubert.Connected.Rank

/-! # Gluing regular Ext on the finite-length rank strata -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep Twisted
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- The finite biproduct of regular Ext from zero through the split rank,
with the morphism induced in each degree. -/
def rationalBernsteinSum (T : CommGroupScheme (Spec (CommRingCat.of k))) :
    (aubertReps.{u,v} hG)ᵒᵖ ⥤ aubertReps.{u,v} hG := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  exact {
    obj X := ⨁ fun j : Fin (splitTorusRank T + 1) => (rationalRegularExt hG j.val).obj X
    map f := biproduct.map (fun j : Fin (splitTorusRank T + 1) =>
      (rationalRegularExt hG j.val).map f)
    map_id _ := by apply biproduct.hom_ext; intro j; simp
    map_comp _ _ := by apply biproduct.hom_ext; intro j; simp }

private theorem sum_finite (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (hfin : RationalRegularExtFiniteLength.{u,v} hG)
    (X : aubertReps.{u,v} hG) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    X.HasFiniteLength → ((rationalBernsteinSum.{u,v} hG T).obj (op X)).HasFiniteLength := by
  intro hX
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let P := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
  have : P.IsClosedUnderBinaryProducts := by
    constructor
    rintro X ⟨p⟩
    exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _)
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
      (P.prop_biprod (p.prop_diag_obj ⟨.left⟩) (p.prop_diag_obj ⟨.right⟩))
  have : P.IsClosedUnderFiniteProducts := .mk'
  let f := fun j : Fin (splitTorusRank T + 1) => (rationalRegularExt.{u,v} hG j.val).obj (op X)
  exact P.prop_of_iso (biproduct.isoProduct f).symm (P.prop_product (f := f) (fun j => hfin j.val X hX))

/-- The contravariant cohomology functor on the full finite-length category.
The maximal split torus determines the upper bound for the finite sum. -/
def rationalBernsteinAction (i : T.toGrp ⟶ G) (_hi : IsMaximalSplitTorus i)
    (hfin : RationalRegularExtFiniteLength.{u,v} hG) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let Q := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
    Q.FullSubcategoryᵒᵖ ⥤ Q.FullSubcategory := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let Q := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
  exact Q.lift (Q.ι.op ⋙ rationalBernsteinSum.{u,v} hG T)
    (fun X => sum_finite hG T hfin X.unop.obj X.unop.property)

private def isoSingle {D : Type*} [Category* D] [HasZeroMorphisms D]
    {J : Type} (f : J → D) [HasBiproduct f] (j : J)
    (hz : ∀ l : J, l ≠ j → IsZero (f l)) : ⨁ f ≅ f j where
  hom := biproduct.π f j
  inv := biproduct.ι f j
  hom_inv_id := by
    apply biproduct.hom_ext
    intro l
    by_cases e : l = j
    · subst l
      simp
    · exact (hz l e).eq_of_tgt _ _
  inv_hom_id := biproduct.ι_π_self f j

/-- Projection from the glued functor onto its support degree. -/
def rationalBernsteinRankIso (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hi : IsMaximalSplitTorus i) (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    (t : ℕ) (hfin : RationalRegularExtFiniteLength.{u,v} hG)
    (hc : RationalBernsteinConcentrationStatement.{u,v}) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let Q := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
    (rationalRankInclusion.{u,v} hG i ν hi hν t).op ⋙ rationalBernsteinAction hG i hi hfin ⋙ Q.ι ≅
      (rationalFiniteRank.{u,v} hG i ν hi hν t).ι.op ⋙
        rationalRegularExt hG (rationalBernsteinDegree T t) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let j : Fin (splitTorusRank T + 1) := ⟨rationalBernsteinDegree T t,
    Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  let E := fun l : Fin (splitTorusRank T + 1) => rationalRegularExt.{u,v} hG l.val
  refine NatIso.ofComponents (fun X => isoSingle
    (fun l => (E l).obj (op X.unop.obj)) j (fun l hl => ?_)) ?_
  · exact (hc k G hG T i ν hi hν t X.unop.obj X.unop.property).1 l.val
      (fun e => hl (Fin.ext e))
  · intro X Y f
    exact biproduct.map_π (fun l => (E l).map f.unop.hom.op) j

end Langlands.Aubert.General.RationalPointFamily
