import Langlands.Ngo.FamilyDiscPatch
import Langlands.GroupScheme.TorsorPatchGluing

/-! # Change of coefficients on the finite family of discs and punctures -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.FamilyDisc

open GroupScheme GroupScheme.Loop Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : X.left)

/-- The map on the coefficient algebras at one point. -/
abbrev atPointMap : atPoint X x A ⟶ atPoint X x B :=
  letI := scalars X x
  coeffMap (X.left.residueField x) f

@[reassoc] lemma discMap_naturality (δ : Coordinate X x) :
    (discSpecMap (atPointMap X f x)).left ≫ discMap X x A δ =
      discMap X x B δ ≫ curveMap X f := by
  let := scalars X x
  exact toFamily_naturality (K := X.left.residueField x) δ.disc f

variable (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (δ : ∀ x : s, Coordinate X x)

/-- Change the test algebra on the complement. -/
def awayMap (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) :
    (Over.map (curveMap X f)).obj (away X B s hs) ⟶ away X A s hs :=
  Over.homMk ((curveMap X f).resLE
    ((family X (test A)).hom ⁻¹ᵁ (marks X s hs).compl)
    ((family X (test B)).hom ⁻¹ᵁ (marks X s hs).compl)
    (by rw [← Scheme.Hom.comp_preimage, curveMap_snd]))
    (Scheme.Hom.resLE_comp_ι _ _)

/-- The coproduct of the coefficient maps on the discs. -/
def discsMap (δ : ∀ x : s, Coordinate X x) :
    (Over.map (curveMap X f)).obj (discs X B s δ) ⟶ discs X A s δ :=
  Over.homMk (Sigma.desc fun x : s => (discSpecMap (atPointMap X f x)).left ≫
    Sigma.ι (fun y : s => whole X y A) x) (by
      change _ ≫ (discs X A s δ).hom = (discs X B s δ).hom ≫ curveMap X f
      apply Sigma.hom_ext
      intro x
      rw [Sigma.ι_comp_desc_assoc, Category.assoc, ι_discs, discMap_naturality, ι_discs_assoc])

@[reassoc (attr := simp)] lemma ι_discsMap (x : s) :
    Sigma.ι (fun y : s => whole X y B) x ≫ (discsMap X f s δ).left =
      (discSpecMap (atPointMap X f x)).left ≫ Sigma.ι (fun y : s => whole X y A) x :=
  Sigma.ι_comp_desc _ _

/-- Change of coefficients on the union of punctured discs. -/
def onPunctures : (∐ fun x : s => punctured X x B) ⟶ (∐ fun x : s => punctured X x A) :=
  Sigma.desc (fun x : s => (puncturedSpecMap (atPointMap X f x)).left ≫
    Sigma.ι (fun y : s => punctured X y A) x)

@[reassoc] lemma inclusion_naturality :
    inclusion X B s ≫ (discsMap X f s δ).left = onPunctures X f s ≫ inclusion X A s := by
  apply Sigma.hom_ext
  intro x
  unfold onPunctures
  rw [ι_inclusion_assoc, ι_discsMap, Sigma.ι_comp_desc_assoc, Category.assoc, ι_inclusion,
    puncture_naturality_assoc]

/-- The puncture map lies over the change of test scheme. -/
def puncturesMap (δ : ∀ x : s, Coordinate X x) :
    (Over.map (curveMap X f)).obj (punctures X B s δ) ⟶ punctures X A s δ :=
  Over.homMk (onPunctures X f s) (by
    change _ ≫ inclusion X A s ≫ (discs X A s δ).hom =
      (inclusion X B s ≫ (discs X B s δ).hom) ≫ curveMap X f
    rw [← Category.assoc, ← inclusion_naturality X f s δ, Category.assoc, Over.w,
      Over.map_obj_hom, Category.assoc])

/-- For any maps of the punctures into the complements, the two diagrams
are related by a refinement over the coefficient change. -/
def refinement (i : punctures X A s δ ⟶ away X A s hs)
    (i' : punctures X B s δ ⟶ away X B s hs) :
    FppfTorsor.Patch.Refinement i (intoDiscs X A s δ)
      ((Over.map (curveMap X f)).map i') ((Over.map (curveMap X f)).map (intoDiscs X B s δ)) where
  u := awayMap X f s hs
  d := discsMap X f s δ
  k := puncturesMap X f s δ
  left := by
    apply Over.OverMorphism.ext
    have : Mono (away X A s hs).hom := by
      change Mono ((family X (test A)).hom ⁻¹ᵁ (marks X s hs).compl).ι
      infer_instance
    apply (cancel_mono (away X A s hs).hom).mp
    exact (Over.w _).trans (Over.w _).symm
  right := Over.OverMorphism.ext (inclusion_naturality X f s δ)

section Gluing

open FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (h : CartierDiagramStatement.{u}) (R : CommAlgCat.{u} k)

/-- The arrow to the complement supplied by the geometric Cartier statement. -/
def intoAway (h : CartierDiagramStatement.{u}) : punctures X R s δ ⟶ away X R s hs :=
  (h X R s hs δ).choose

lemma isCartierPatch : IsCartierPatch (ideal X R s hs) (intoAway X s hs δ R h)
    (intoDiscs X R s δ) := (h X R s hs δ).choose_spec

/-- The geometric statement and Cartier gluing give restriction equivalences
for torsors in every affine family. -/
def torsorEquivalence (ht : CartierPatchingStatement.{u}) (G : GroupScheme (curve X R))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    FppfTorsor G ≌ Patch G (intoAway X s hs δ R h) (intoDiscs X R s δ) := by
  letI := ht G _ _ _ (isCartierPatch X s hs δ h R)
  exact (restrictPatch G _ _).asEquivalence

/-- With Cartier gluing for maps, the same diagram gives the equivalence for
pairs of a torsor and an equivariant map to an affine target. -/
def pairsEquivalence (ht : CartierPatchingStatement.{u}) (hm : CartierSectionStatement.{u})
    (G : GroupScheme (curve X R)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (Z : Over (curve X R)) [ModObj G.X Z]
    [IsAffineHom Z.hom] :
    QuotientObject G Z ≌ SectionPatch G Z (intoAway X s hs δ R h) (intoDiscs X R s δ) := by
  letI := QuotientObject.restrictPatch_cartier G Z _ _ ht hm (isCartierPatch X s hs δ h R)
  exact (QuotientObject.restrictPatch G Z _ _).asEquivalence

/-- The comparison of spans for the arrows supplied by the Cartier statement. -/
def change (h : CartierDiagramStatement.{u}) :=
  refinement X f s hs δ (intoAway X s hs δ A h) (intoAway X s hs δ B h)

end Gluing

end Langlands.Ngo.FamilyDisc
