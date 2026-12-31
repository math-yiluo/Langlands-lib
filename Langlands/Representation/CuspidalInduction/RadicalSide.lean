import Langlands.Representation.CuspidalInduction.GermOrder

/-! When crossing a wall the direction can be tilted by a tangent
vector. Extended affine roots on the wall have the same weak sign at
the actual point and at a small positive multiple of the normal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
variable {Z : P.CentralizerFiltration} (h : RootMotion.RootData Z) {x y : P.Apartment}
open RootMotion

variable {S : Set (TranslationSpace P.i)}
    (hx : 0 ∈ S) (near : ∀ a ∈ S, a +ᵥ x ∈ facetClosure P.affineRoots x)
    (face : x ∈ facetClosure P.affineRoots y)
    {v : TranslationSpace P.i}
    (side : ∃ w ∈ vectorSpan ℝ S, ∃ r : ℝ, 0 < r ∧ y -ᵥ x = w + r • v)

include h hx near face side

theorem increasing (a : relativeRoots P.i) (slope : 0 ≤ rootForm P.i a v) :
    P.filtration x a.val 0 ≤ P.filtration y a.val 0 := by
  intro g hg
  by_cases e : g = 1
  · exact e.symm ▸ (P.filtration y a.val 0).one_mem
  obtain ⟨ψ,hψ,lin,val⟩ := P.apartment.exists_extendedAffineRoot_of_ne_one y a.property hg.1 e
  have h₀ : (0:ℝ) ≤ ψ x := by
    have q : ((0:ℝ) : WithTop ℝ) ≤ x.val a.val g := hg.2
    rw [val,WithTop.coe_le_coe] at q
    exact q
  refine ⟨hg.1,?_⟩
  rw [val,WithTop.coe_le_coe]
  rcases P.apartment.sign_eq_zero_or_eq_of_extendedAffineRoot
    h.apartment.mem_or_two_smul_mem face hψ with zero | signs
  · obtain ⟨w,hw,r,hr,path⟩ := side
    have atX := sign_eq_zero_iff.mp zero
    have vanish := zero_on_cell h.apartment hx near hw hψ atX
    have inc : 0 ≤ ψ.linear (y -ᵥ x) := by
      rw [path,map_add,vanish,zero_add,map_smul,lin,smul_eq_mul]
      exact mul_nonneg hr.le slope
    rwa [AffineMap.linear_apply_vsub,vsub_eq_sub,atX,sub_zero] at inc
  apply le_of_not_gt
  intro neg
  exact (not_lt_of_ge h₀) (sign_eq_neg_one_iff.mp (signs.trans (sign_neg neg)))

theorem radical_incidence :
    positive P.i v ⊓ P.parahoricAt x ≤ P.parahoricAt y := by
  obtain ⟨ν,_,refineSigns,cover⟩ := h.in_chamber x v
  refine cover.trans (iSup_le fun a => ?_)
  exact (increasing h hx near face side ⟨a.val,a.property.1⟩
    (refineSigns _ a.property.2)).trans
      ((Z.filtration_le_moyPrasad y ⟨a.val,a.property.1⟩ 0).trans (Z.moyPrasad_le_parahoricAt y 0))

end CuspidalInduction.Connected
