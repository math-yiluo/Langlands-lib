import Langlands.Representation.CuspidalInduction.RadicalSide

/-! The two radical intersections at a crossing can now be read off
from a strict product on each side. In particular the opposite weak
intersection does not require a conjectural factorization of the whole
wall parahoric. -/
noncomputable section
namespace CuspidalInduction
universe u
section
variable {G : Type u} [Group G] {U Q L H J : Subgroup G}

theorem strict_intersection (small : J ≤ H) (gen : H ≤ (L ⊓ H) ⊔ J)
    (norm : ∀ l ∈ L ⊓ H, MovesGroup l J J)
    (act : ∀ l ∈ L, MovesGroup l Q Q)
    (sep : ∀ q ∈ Q, ∀ l ∈ L, q*l ∈ U → q*l = 1)
    (prod : OrderedOnto J (Q ⊓ J) (L ⊓ J) (U ⊓ J)) : U ⊓ H = U ⊓ J := by
  apply le_antisymm _ (inf_le_inf_left _ small)
  intro m hm
  obtain ⟨l,hl,j,hj,eq⟩ := product_of_normalizes norm (gen hm.2)
  obtain ⟨q,hq,a,ha,u,hu,rfl⟩ := prod j hj
  have e : l*q*l⁻¹*(l*a)*u = m := by rw [← eq];group
  have t := U.mul_mem hm.1 (U.inv_mem hu.1)
  rw [← e,mul_inv_cancel_right] at t
  have hit := sep _ ((act l hl.1 q).mp hq.1) _ (L.mul_mem hl.1 ha.1) t
  rw [hit,one_mul] at e
  exact e ▸ hu

end
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building RootMotion AffineRootSystem
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {Z : P.CentralizerFiltration}
    (A : RootData Z)
    {x y : P.Apartment} {v : TranslationSpace P.i}
    {H S : Set (TranslationSpace P.i)}
include A

theorem strict_radical (hx : 0 ∈ H)
    (inside : ∀ w ∈ H, w +ᵥ x ∈ facetClosure P.affineRoots y)
    (hv : v ∈ vectorSpan ℝ H)
    (prod : OrderedOnto (Z.moyPrasadPlus y 0)
      (positive P.i (-v) ⊓ Z.moyPrasadPlus y 0)
      (middle P.i v ⊓ Z.moyPrasadPlus y 0)
      (positive P.i v ⊓ Z.moyPrasadPlus y 0)) :
    positive P.i v ⊓ P.parahoricAt y =
      positive P.i v ⊓ Z.moyPrasadPlus y 0 :=
  strict_intersection (RootData.strict_sub Z y 0) (generate A.apartment Z hx inside hv)
    (fun _ hl => A.stable hl.2 0) (A.normalizes_opposite v) (separate (P := P) v) prod

theorem side_identity (hx : 0 ∈ S) (wall : S ⊆ H)
    (near : ∀ a ∈ S, a +ᵥ x ∈ facetClosure P.affineRoots x)
    (inside : ∀ w ∈ H, w +ᵥ x ∈ facetClosure P.affineRoots y)
    (hv : v ∈ vectorSpan ℝ H)
    (side : ∃ w ∈ vectorSpan ℝ S, ∃ r : ℝ, 0 < r ∧ y -ᵥ x = w + r • v)
    (prod : OrderedOnto (Z.moyPrasadPlus y 0)
      (positive P.i (-v) ⊓ Z.moyPrasadPlus y 0)
      (middle P.i v ⊓ Z.moyPrasadPlus y 0)
      (positive P.i v ⊓ Z.moyPrasadPlus y 0)) :
    positive P.i v ⊓ P.parahoricAt x =
      positive P.i v ⊓ Z.moyPrasadPlus y 0 := by
  have face : x ∈ facetClosure P.affineRoots y := by simpa using inside 0 (wall hx)
  have le := parahoric_face A face
  rw [← strict_radical A (wall hx) inside hv prod]
  exact le_antisymm (le_inf inf_le_left (radical_incidence A hx near face side))
    (inf_le_inf_left _ le)

end Connected
end CuspidalInduction
