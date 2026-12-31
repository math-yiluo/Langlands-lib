import Langlands.Representation.CuspidalInduction.FacetFix
import Langlands.Representation.CuspidalInduction.SideIdentity
import Langlands.Representation.CuspidalInduction.PanelGroup

/-! Reduce all group data at a zero-depth crossing to the two
root-depth identities, a strict product and the ordinary open cell.
No factorization of the whole wall parahoric is needed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
variable {Z : D.CentralizerFiltration} (h : RootMotion.RootData Z) {x y : D.Apartment}
open RootMotion
omit h in
theorem group_at_wall (A : RootData Z) (tr : Transport D)
    {z : D.Apartment} {H : Set (TranslationSpace D.i)} (hx : 0 ∈ H)
    (inside : ∀ w ∈ H, w +ᵥ x ∈ facetClosure D.affineRoots y)
    {v : TranslationSpace D.i} (hv : v ∈ vectorSpan ℝ H)
    (incoming : positive D.i (-v) ⊓ D.parahoricAt x =
      positive D.i (-v) ⊓ Z.moyPrasadPlus y 0)
    (outgoing : positive D.i v ⊓ D.parahoricAt x =
      positive D.i v ⊓ Z.moyPrasadPlus z 0)
    (normal : ∀ l ∈ middle D.i v, MovesGroup l (positive D.i (-v)) (positive D.i (-v)))
    (cell : ∀ q ∈ positive D.i (-v), ∀ l ∈ middle D.i v,
      q*l ∈ positive D.i v → q*l = 1)
    (prod : OrderedOnto (Z.moyPrasadPlus y 0)
      (positive D.i (-v) ⊓ Z.moyPrasadPlus y 0)
      (middle D.i v ⊓ Z.moyPrasadPlus y 0)
      (positive D.i v ⊓ Z.moyPrasadPlus y 0)) :
    PanelGroup (K D (D.apartmentMap x)) (K D (D.apartmentMap y))
      (Z.moyPrasadPlus y 0) (Z.moyPrasadPlus z 0)
      (middle D.i v) (positive D.i v) (positive D.i (-v)) := by
  have face : x ∈ facetClosure D.affineRoots y := by simpa using inside 0 hx
  have le := incident A tr face
  rw [tr.standard,tr.standard] at le ⊢
  exact ⟨le,RootData.strict_sub Z y 0,incoming,outgoing,generate A.apartment Z hx inside hv,
    (fun _ hl => A.stable hl.2 0),normal,cell,prod⟩

end CuspidalInduction.Connected
