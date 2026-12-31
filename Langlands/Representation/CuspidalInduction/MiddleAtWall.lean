import Langlands.Representation.CuspidalInduction.GermOrder
/-! The stationary intersection at a transverse panel crossing.
Projecting the crossing direction to its normal can change the Levi.
A root vanishing on the new normal and on the panel cannot jump from
strict to weak zero along either actual oblique segment. -/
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
open AffineRootSystem ValuationBuildingData
variable {x y : P.Apartment} {v : TranslationSpace P.i}
    {S : Set (TranslationSpace P.i)}
    (hx : 0 ∈ S) (near : ∀ a ∈ S, a +ᵥ x ∈ facetClosure P.affineRoots x)
    (face : x ∈ facetClosure P.affineRoots y)
    (side : ∃ w ∈ vectorSpan ℝ S, ∃ t : ℝ, y -ᵥ x = w + t • v)

include A hx near face side

theorem stationary_at_wall (a : relativeRoots P.i) (ha : rootForm P.i a v = 0)
    {r : ℝ≥0} (hr : 0 < r) : P.filtration y a.val r ≤ Z.moyPrasadPlus x 0 := by
  intro g hg
  by_cases eq : g = 1
  · exact eq.symm ▸ (Z.moyPrasadPlus x 0).one_mem
  obtain ⟨ψ,hψ,lin,val⟩ := P.apartment.exists_extendedAffineRoot_of_ne_one x a.property hg.1 eq
  have pos : 0 < ψ y := by
    have z : ((r:ℝ) : WithTop ℝ) ≤ y.val a.val g := hg.2
    rw [val,WithTop.coe_le_coe] at z
    exact lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hr) z
  have good : 0 < ψ x := by
    rcases P.apartment.sign_eq_zero_or_eq_of_extendedAffineRoot
      A.apartment.mem_or_two_smul_mem face hψ with zero|e
    · have atX := sign_eq_zero_iff.mp zero
      obtain ⟨w,hw,t,path⟩ := side
      have vanish := Connected.zero_on_cell A.apartment hx near hw hψ atX
      have u : ψ.linear (y -ᵥ x) = 0 := by
        rw [path,map_add,vanish,zero_add,map_smul,lin,ha,smul_zero]
      rw [AffineMap.linear_apply_vsub,vsub_eq_sub,atX,sub_zero] at u
      exact (pos.ne' u).elim
    exact sign_eq_one_iff.mp (e.trans (sign_pos pos))
  apply Connected.strict_root Z x a
  exact KPApartmentData.mem_filtrationPlus.mpr ⟨hg.1,by rw [val,WithTop.coe_lt_coe]; exact good⟩

theorem middle_at_wall :
    middle P.i v ⊓ Z.moyPrasadPlus y 0 = middle P.i v ⊓ Z.moyPrasadPlus x 0 := by
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (strict_face A face))
  intro g hg
  obtain ⟨r,lt,hr⟩ := (RootData.strict_mem Z y 0 g).mp hg.2
  have mem : g ∈ neutral Z y r v := by rw [← middle_level A y lt];exact ⟨hg.1,hr⟩
  have sub : neutral Z y r v ≤ Z.moyPrasadPlus x 0 := by
    apply sup_le
    · exact (Z.image_le_moyPrasad x r).trans (le_iSup₂_of_le r lt le_rfl)
    exact iSup₂_le fun a ha => stationary_at_wall A hx near face side a ha lt
  exact sub mem

end CuspidalInduction.RootMotion
