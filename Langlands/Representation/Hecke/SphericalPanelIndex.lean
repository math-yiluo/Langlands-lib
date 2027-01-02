import Langlands.Geometry.Building.RankOneIwahoriIndex
import Langlands.Geometry.Building.ChamberSimpleFactorizationProof
import Langlands.Geometry.Building.RootGroupParahoricFiltrationProof
import Langlands.Geometry.Building.ChamberWallRootGroups
import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.DoubleCosetMeasure

/-! # The simple Iwahori index from the wall root group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.Geometry.Building.AffineRootSystem Langlands.HarishChandraSchwartz

namespace Langlands.Hecke.SphericalTranslation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (P : ParahoricBuildingData G)
  (hA : P.apartment.SatisfiesApartmentAxioms P.centralizer)

include hA in
theorem panel_index [P.normalizerZero.Normal] {C : Set P.Apartment} (hC : IsChamber P.affineRoots C)
    {ψ : P.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ ∈ simpleAffineRoots P.affineRoots C)
    {a : relativeRoots P.i} (ha : ψ.linear = rootForm P.i a)
    {v : TranslationSpace P.i} (hv : IsCoroot P.affineRoots ψ v) (n : normalizerPoints P.i)
    (hn : P.apartment.normalizerAffineEquiv n = affineReflection ψ hv.1) :
    doubleCosetIndex (P.parahoric C) (n : rationalPoints G) =
      (P.apartment.affineRootGroupPlus a ψ).relIndex (P.apartment.affineRootGroup a ψ) := by
  let s := affineReflection ψ hv.1
  let J := P.parahoric (s '' C)
  let U := P.apartment.affineRootGroup a ψ
  have hJ : conjSubgroup (n : rationalPoints G) (P.parahoric C) = J := by
    have he : n • C = s '' C := by rw [P.smul_set_eq_image, hn]
    ext g
    rw [mem_conjSubgroup, ← P.mem_parahoric_smul_iff, he]
  have hU : U ≤ P.parahoric C := P.affineRootGroup_le_parahoric ha
    (fun z hz => (hψ.1.2 z hz).le)
  have hd (b) (hb : b ∈ P.parahoric C) : ∃ u ∈ U, u⁻¹ * b ∈ J := by
    obtain ⟨k, hk, u, hu, he⟩ := chamberSimpleFactorization F G P hA C hC ψ hψ a ha v hv
      b⁻¹ ((P.parahoric C).inv_mem hb)
    refine ⟨u⁻¹, U.inv_mem hu, ?_⟩
    have hb' : b = u⁻¹ * k⁻¹ := by rw [← mul_inv_rev, ← he, inv_inv]
    rw [hb', inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    exact J.inv_mem hk
  obtain ⟨x, y, hx, hy, hzero⟩ := exists_mem_facetClosure_of_mem_simpleAffineRoots hψ
  have hxC : x ∈ C := hx ▸ mem_facet_self _ _
  have hs := affineReflection_mem_rootStabilizer hv
  have hy' := (mem_facetClosure_apply_iff hs y x).mpr hy
  rw [affineReflection_apply_of_mem _ _ (mem_hyperplane.mpr hzero)] at hy'
  have hneg : ψ (s x) < 0 := by
    rw [show ψ (s x) = -ψ x from apply_affineReflection _ _ _]
    exact neg_neg_of_pos (hψ.1.2 x hxC)
  have he := P.apartment.rootFixer_eq_affineRootGroupPlus_of_mem_facetClosure hA.mem_or_two_smul_mem
    (hC.image hs) (Set.mem_image_of_mem s hxC) hy' ha hzero hneg
  have hi : J ⊓ U = P.apartment.affineRootGroupPlus a ψ := by
    refine le_antisymm ?_ (le_inf ?_ (P.apartment.affineRootGroupPlus_le _ _))
    · intro g hg
      rw [← he]
      have hgroot := P.apartment.affineRootGroup_le_rootGroupPoints _ _ hg.2
      refine P.apartment.mem_rootFixer.mpr ⟨hgroot, ?_⟩
      intro z hz
      exact rootGroupParahoricFiltration F G P hA a z
        ⟨hgroot, P.parahoric_anti (Set.singleton_subset_iff.mpr hz) hg.1⟩
    · rw [← he]
      exact P.rootFixer_le_parahoric _ _
  rw [doubleCosetIndex, hJ, relIndex_eq_relIndex_of_forall_exists hU hd,
    ← Subgroup.inf_relIndex_right J U, hi]

end Langlands.Hecke.SphericalTranslation
