import Langlands.Representation.CuspidalInduction.Boundary
import Langlands.Representation.CuspidalInduction.OnRay
import Langlands.Representation.CuspidalInduction.RealOrder
import Langlands.Representation.CuspidalInduction.PanelGroup

/-! Both directions of face comparison come directly from the root
filtration inequalities. The incoming parahoric product follows from
the strict product and generation by tangent directions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    {Z : P.CentralizerFiltration} (A : RootData Z)

open AffineRootSystem ValuationBuildingData Filter Topology
variable {x y : P.Apartment} {v : TranslationSpace P.i}

include A in
theorem strict_face (face : x ∈ facetClosure P.affineRoots y) :
    Z.moyPrasadPlus x 0 ≤ Z.moyPrasadPlus y 0 := by
  apply iSup₂_le
  intro r hr
  rw [kp_weak]
  apply sup_le
  · exact (Z.image_le_moyPrasad y r).trans (le_iSup₂_of_le r hr le_rfl)
  apply iSup_le
  intro a g hg
  apply Connected.strict_root Z y a
  apply (P.apartment.filtration_comparison_of_mem_facetClosure
    A.apartment.mem_or_two_smul_mem face a.property).1
  apply KPApartmentData.mem_filtrationPlus.mpr
  exact ⟨hg.1,lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mpr hr)) hg.2⟩

include A in
theorem parahoric_face (face : x ∈ facetClosure P.affineRoots y) :
    P.parahoricAt y ≤ P.parahoricAt x := by
  rw [← Z.moyPrasad_zero y,← Z.moyPrasad_zero x,kp_weak,kp_weak]
  refine sup_le_sup le_rfl (iSup_mono fun a => ?_)
  exact (P.apartment.filtration_comparison_of_mem_facetClosure
    A.apartment.mem_or_two_smul_mem face a.property).2

include A

theorem weak_germ {t : ℝ} (ht : 0 < t)
    (face : x ∈ facetClosure P.affineRoots (t • v +ᵥ x)) :
    positive P.i v ⊓ P.parahoricAt x =
      positive P.i v ⊓ Z.moyPrasadPlus (t • v +ᵥ x) 0 := by
  have lift := step_strict A 0 x v ht
  rw [Z.moyPrasad_zero] at lift
  exact le_antisymm (le_inf inf_le_left lift)
    (inf_le_inf_left _ ((RootData.strict_sub Z _ _).trans (parahoric_face A face)))

theorem backward_germ {t : ℝ} (ht : 0 < t)
    (face : x ∈ facetClosure P.affineRoots (t • v +ᵥ x)) :
    positive P.i (-v) ⊓ Z.moyPrasadPlus (t • v +ᵥ x) 0 =
      positive P.i (-v) ⊓ Z.moyPrasadPlus x 0 := by
  have le := shrink A x 0 v ht.le
  simp only [ray,zero_smul,zero_vadd] at le
  exact le_antisymm le (inf_le_inf_left _ (strict_face A face))

theorem germ_generators {t : ℝ} (ht : 0 < t)
    (face : x ∈ facetClosure P.affineRoots (t • v +ᵥ x)) :
    P.parahoricAt (t • v +ᵥ x) ≤
      (middle P.i v ⊓ P.parahoricAt (t • v +ᵥ x)) ⊔ Z.moyPrasadPlus (t • v +ᵥ x) 0 := by
  let H : Set (TranslationSpace P.i) := {0,t • v}
  have zero : 0 ∈ H := Set.mem_insert _ _
  have tip : t • v ∈ H := Set.mem_insert_of_mem _ rfl
  have dir : v ∈ vectorSpan ℝ H := by
    have z := vsub_mem_vectorSpan ℝ tip zero
    have e := (vectorSpan ℝ H).smul_mem t⁻¹ z
    simpa [inv_smul_smul₀ ht.ne'] using e
  refine Connected.generate A.apartment Z (x := x) zero ?_ dir
  rintro w (rfl | hw)
  · rw [zero_vadd]
    exact face
  rw [show w = t • v from hw]
  exact mem_facetClosure_self _ _

theorem germ_order {t : ℝ} (ht : 0 < t)
    (face : x ∈ facetClosure P.affineRoots (t • v +ᵥ x)) :
    OrderedOnto (P.parahoricAt (t • v +ᵥ x)) (positive P.i v ⊓ P.parahoricAt x)
      (middle P.i v ⊓ P.parahoricAt x) (positive P.i (-v) ⊓ Z.moyPrasadPlus x 0) := by
  have sep := separate (P := P) (-v)
  rw [neg_neg] at sep
  simp only [middle,zero_neg] at sep
  have p : PanelGroup (P.parahoricAt x) (P.parahoricAt (t • v +ᵥ x))
      (Z.moyPrasadPlus (t • v +ᵥ x) 0) (P.parahoricAt x)
      (middle P.i v) (positive P.i (-v)) (positive P.i v) :=
    ⟨parahoric_face A face,RootData.strict_sub Z _ _,weak_germ A ht face,
      rfl,germ_generators A ht face,fun _ hl => A.stable hl.2 0,A.normalizes v,sep,
      (strict_order A (t • v +ᵥ x) 0 v).reverse⟩
  rw [← backward_germ A ht face]
  exact p.weak

end CuspidalInduction.RootMotion
