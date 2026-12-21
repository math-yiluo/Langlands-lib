import Langlands.Representation.Aubert.General.FiniteLengthAction
import Langlands.Representation.Aubert.General.RationalContragredientFiniteLengthProof
import Langlands.Representation.Aubert.General.RationalPointFamily
import Langlands.Representation.Category.ContragredientAdjunction

/-!
# The smooth contragredient on finite-length representations

For a topological group `H` whose smooth contragredient preserves finite length, the
smooth contragredient restricts to a contravariant functor `V` on the full subcategory
of finite-length complex smooth representations. When compact open subgroups are
cofinal and finite-length representations are admissible, bidual evaluation makes `V`
an anti-equivalence: `V.rightOp` and `V` are mutually inverse.

Both hold for `G(k) = RationalPoint k G.X`, `G` connected reductive over a
nonarchimedean local field `k`, with its point topology (Renard VI.6.3 and I.5.1).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u uG uV

namespace Langlands.SmoothRep

variable {H : Type uG} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The smooth contragredient as a contravariant endofunctor of the full subcategory of
finite-length complex smooth representations of `H`, for `H` whose smooth contragredient
preserves finite length. -/
def finiteLengthContragredient
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H) :
    (finiteLengthProperty.{uG, uV} H).FullSubcategoryᵒᵖ ⥤
      (finiteLengthProperty.{uG, uV} H).FullSubcategory :=
  (finiteLengthProperty.{uG, uV} H).lift
    ((finiteLengthProperty.{uG, uV} H).ι.op ⋙ contragredientFunctor)
    (fun X => hc X.unop.obj X.unop.property)

@[simp]
theorem finiteLengthContragredient_obj_obj
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    (X : (finiteLengthProperty.{uG, uV} H).FullSubcategoryᵒᵖ) :
    ((finiteLengthContragredient hc).obj X).obj = X.unop.obj.contragredient := rfl

@[simp]
theorem finiteLengthContragredient_map_hom
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    {X Y : (finiteLengthProperty.{uG, uV} H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    ((finiteLengthContragredient hc).map f).hom = contragredientHom f.unop.hom := rfl

/-- The bidual evaluation isomorphism of an admissible representation is bidual
evaluation. -/
theorem bidualIso_hom (hG : CompactOpenCofinal H) (A : SmoothRep.{0, uG, uV} ℂ H)
    (hA : A.IsAdmissible) : (bidualIso hG A hA).hom = bidualHom A :=
  hom_ext' rfl

/-- Bidual evaluation `X ≅ X∨∨` on finite-length representations, natural in `X`, when
compact open subgroups are cofinal and finite-length representations are admissible. -/
def finiteLengthBidualIso
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    (hcof : CompactOpenCofinal H)
    (ha : ∀ A : SmoothRep.{0, uG, uV} ℂ H, A.HasFiniteLength → A.IsAdmissible) :
    𝟭 (finiteLengthProperty.{uG, uV} H).FullSubcategory ≅
      (finiteLengthContragredient hc).rightOp ⋙ finiteLengthContragredient hc :=
  NatIso.ofComponents
    (fun X => (finiteLengthProperty.{uG, uV} H).isoMk (bidualIso hcof X.obj (ha X.obj X.property)))
    (fun {X Y} f => by
      apply ObjectProperty.hom_ext
      change f.hom ≫ (bidualIso hcof Y.obj (ha Y.obj Y.property)).hom =
        (bidualIso hcof X.obj (ha X.obj X.property)).hom ≫
          contragredientHom (contragredientHom f.hom)
      rw [bidualIso_hom, bidualIso_hom]
      exact bidualHom_naturality f.hom)

@[simp]
theorem finiteLengthBidualIso_hom_app_hom
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    (hcof : CompactOpenCofinal H)
    (ha : ∀ A : SmoothRep.{0, uG, uV} ℂ H, A.HasFiniteLength → A.IsAdmissible)
    (X : (finiteLengthProperty.{uG, uV} H).FullSubcategory) :
    ((finiteLengthBidualIso hc hcof ha).hom.app X).hom = bidualHom X.obj :=
  bidualIso_hom hcof X.obj (ha X.obj X.property)

/-- The smooth contragredient is an anti-autoequivalence of the finite-length
representations: its functor is `V.rightOp` and its inverse is `V`, for
`V = finiteLengthContragredient hc`. -/
def finiteLengthContragredientEquivalence
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    (hcof : CompactOpenCofinal H)
    (ha : ∀ A : SmoothRep.{0, uG, uV} ℂ H, A.HasFiniteLength → A.IsAdmissible) :
    (finiteLengthProperty.{uG, uV} H).FullSubcategory ≌
      (finiteLengthProperty.{uG, uV} H).FullSubcategoryᵒᵖ :=
  CategoryTheory.Equivalence.mk (finiteLengthContragredient hc).rightOp (finiteLengthContragredient hc)
    (finiteLengthBidualIso hc hcof ha)
    (NatIso.ofComponents (fun X => ((finiteLengthBidualIso hc hcof ha).app X.unop).op)
      (fun f => Quiver.Hom.unop_inj
        ((finiteLengthBidualIso hc hcof ha).hom.naturality f.unop).symm))

@[simp]
theorem finiteLengthContragredientEquivalence_functor
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    (hcof : CompactOpenCofinal H)
    (ha : ∀ A : SmoothRep.{0, uG, uV} ℂ H, A.HasFiniteLength → A.IsAdmissible) :
    (finiteLengthContragredientEquivalence hc hcof ha).functor =
      (finiteLengthContragredient hc).rightOp := rfl

@[simp]
theorem finiteLengthContragredientEquivalence_inverse
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    (hcof : CompactOpenCofinal H)
    (ha : ∀ A : SmoothRep.{0, uG, uV} ℂ H, A.HasFiniteLength → A.IsAdmissible) :
    (finiteLengthContragredientEquivalence hc hcof ha).inverse =
      finiteLengthContragredient hc := rfl

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The smooth contragredient on finite-length complex smooth representations of
`G(k) = RationalPoint k G.X` with its point topology, for `G` connected reductive over the
nonarchimedean local field `k`. The topological-group structure used to form the
contragredient is `rationalPoint_isTopologicalGroup`; any other one gives the same functor,
since being a topological group is a proposition. -/
def rationalFiniteLengthContragredient (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (SmoothRep.finiteLengthProperty.{u, uV} (RationalPoint k G.X)).FullSubcategoryᵒᵖ ⥤
      (SmoothRep.finiteLengthProperty.{u, uV} (RationalPoint k G.X)).FullSubcategory := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  exact SmoothRep.finiteLengthContragredient
    (rationalPointsContragredientFiniteLength.{u, uV} k G hG)

/-- The smooth contragredient is an anti-autoequivalence of the finite-length complex
smooth representations of `G(k)`: its functor is
`(rationalFiniteLengthContragredient hG).rightOp`, its inverse is
`rationalFiniteLengthContragredient hG`, and its unit is bidual evaluation. -/
def rationalFiniteLengthContragredientEquivalence (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (SmoothRep.finiteLengthProperty.{u, uV} (RationalPoint k G.X)).FullSubcategory ≌
      (SmoothRep.finiteLengthProperty.{u, uV} (RationalPoint k G.X)).FullSubcategoryᵒᵖ := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  exact SmoothRep.finiteLengthContragredientEquivalence
    (rationalPointsContragredientFiniteLength.{u, uV} k G hG)
    (Plancherel.rationalPoint_compactOpenCofinal k G)
    (rationalPointsFiniteLengthAdmissible.{u, uV} k G hG)

theorem rationalFiniteLengthContragredientEquivalence_inverse (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (rationalFiniteLengthContragredientEquivalence.{u, uV} hG).inverse =
      rationalFiniteLengthContragredient.{u, uV} hG := rfl

theorem rationalFiniteLengthContragredientEquivalence_functor (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (rationalFiniteLengthContragredientEquivalence.{u, uV} hG).functor =
      (rationalFiniteLengthContragredient.{u, uV} hG).rightOp := rfl

end Langlands.Aubert.General.RationalPointFamily
