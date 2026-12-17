import Langlands.Ngo.FamilyDiscChange
import Langlands.AlgebraicGeometry.BundlePatchChange

/-! # Vector bundles and changes of coefficients on a marked curve -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Ngo.FamilyDisc

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (δ : ∀ x : s, Coordinate X x) (h : CartierDiagramStatement.{u})
  (hb : BundlePatch.CartierStatement.{u})
  (R : CommAlgCat.{u} k) {A B : CommAlgCat.{u} k} (f : A ⟶ B)

/-- Bundles on the complement and the discs identified over the punctures. -/
abbrev BundleData :=
  BundlePatch.Patch (intoAway X s hs δ R h) (intoDiscs X R s δ)

/-- The actual restriction functor on finite locally free sheaves. -/
def bundleRestriction : BundlePatch.Bundle (curve X R) ⥤ BundleData X s hs δ h R :=
  BundlePatch.restrict _ _

/-- Apply the Cartier square equivalence to the marked curve. -/
def bundleGluing : BundlePatch.Bundle (curve X R) ≌ BundleData X s hs δ h R := by
  let := hb _ _ _ (isCartierPatch X s hs δ h R)
  exact (BundlePatch.restrict (intoAway X s hs δ R h) (intoDiscs X R s δ)).asEquivalence

/-- Pull back the pieces and transition along a coefficient morphism. -/
def bundleChange : BundleData X s hs δ h A ⥤ BundleData X s hs δ h B :=
  BundlePatch.change (curveMap X f) _ _ (change X f s hs δ h)

/-- Restriction commutes with changing coefficients without any flatness hypothesis. -/
def bundleRestrictionIso :
    BundlePatch.pull (curveMap X f) ⋙ bundleRestriction X s hs δ h B ≅
      bundleRestriction X s hs δ h A ⋙ bundleChange X s hs δ h f :=
  BundlePatch.restrictIso (curveMap X f) _ _ (change X f s hs δ h)

/-- The gluing comparison is natural for all compatible pairs of linear maps. -/
def bundleGluingIso :
    (bundleGluing X s hs δ h hb A).inverse ⋙ BundlePatch.pull (curveMap X f) ≅
      bundleChange X s hs δ h f ⋙ (bundleGluing X s hs δ h hb B).inverse := by
  let := hb _ _ _ (isCartierPatch X s hs δ h A)
  let := hb _ _ _ (isCartierPatch X s hs δ h B)
  exact BundlePatch.glueIso (curveMap X f) _ _ (change X f s hs δ h)

end Langlands.Ngo.FamilyDisc
