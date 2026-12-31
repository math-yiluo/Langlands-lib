import Langlands.Representation.CuspidalInduction.PlaneStep
import Langlands.Representation.CuspidalInduction.SideIdentity

/-! A single panel supplies the transverse direction as well as the
normal switch, without changing either of the endpoints. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem
open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
attribute [local instance] affineSource pointTopology
namespace Slice
variable {Z : D.CentralizerFiltration} {K : D.ReducedBuilding → Subgroup (rationalPoints G)}
    {r : ℝ≥0} (B : Slice D Z r K) (P : Plane D) {y z : D.Apartment}
    {w : TranslationSpace D.i}
structure Panel (D : ParahoricBuildingData G) (y z : D.Apartment) (w : TranslationSpace D.i) where
  x : D.Apartment
  S : Set (TranslationSpace D.i)
  H : Set (TranslationSpace D.i)
  H' : Set (TranslationSpace D.i)
  wall : S ⊆ H
  wall' : S ⊆ H'
  hx : 0 ∈ S
  near : ∀ a ∈ S, a +ᵥ x ∈ facetClosure D.affineRoots x
  inside : ∀ a ∈ H, a +ᵥ x ∈ facetClosure D.affineRoots y
  inside' : ∀ a ∈ H', a +ᵥ x ∈ facetClosure D.affineRoots z
  dir : w ∈ vectorSpan ℝ H
  dir' : w ∈ vectorSpan ℝ H'
  back : ∃ a ∈ vectorSpan ℝ S, ∃ t : ℝ, 0 < t ∧ y -ᵥ x = a + t • (-w)
  forth : ∃ a ∈ vectorSpan ℝ S, ∃ t : ℝ, 0 < t ∧ z -ᵥ x = a + t • w

theorem Panel.step (H : Panel D y z w) (A : RootData Z) :
    Step Z 0 w y z := by
  have outgoing := Connected.side_identity A H.hx H.wall' H.near H.inside' H.dir' H.forth
    (strict_order A z 0 w)
  have incoming := Connected.side_identity A H.hx H.wall H.near H.inside
    ((vectorSpan ℝ H.H).neg_mem H.dir) H.back (strict_order A y 0 (-w))
  have face : H.x ∈ facetClosure D.affineRoots y := by simpa using H.inside 0 (H.wall H.hx)
  have face' : H.x ∈ facetClosure D.affineRoots z := by simpa using H.inside' 0 (H.wall' H.hx)
  have ly := (RootData.strict_sub Z y 0).trans (parahoric_face A face)
  have lz := (RootData.strict_sub Z z 0).trans (parahoric_face A face')
  obtain ⟨a,ha,t,_,back⟩ := H.back
  obtain ⟨b,hb,u,_,forth⟩ := H.forth
  have one := middle_at_wall A H.hx H.near face
    (v := w) ⟨a,ha,-t,by rw [neg_smul,back,smul_neg]⟩
  have two := middle_at_wall A H.hx H.near face' (v := w) ⟨b,hb,u,forth⟩
  exact ⟨one.trans two.symm,(inf_le_inf_left _ ly).trans outgoing.le,(inf_le_inf_left _ lz).trans incoming.le⟩

end Slice
end CuspidalInduction.RootMotion
