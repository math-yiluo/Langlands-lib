import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.Geometry.Building.KPDegenerateCosetDeeperLatticeStatement
import Langlands.Geometry.Building.KPLieCocharacterRootSupportProof
import Langlands.Geometry.Building.KPLieCosetPromotionProof
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.Geometry.Building.KPParahoricFixerComparison

/-! # A degenerate Lie coset lies in a deeper lattice -/

noncomputable section

universe u

open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
open Langlands.GroupScheme
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

namespace Langlands.Geometry.Building

/-- The deeper-lattice step of Kaletha–Prasad, Proposition 13.6.7. -/
theorem degenerateLieCosetInDeeperLattice : DegenerateLieCosetInDeeperLatticeStatement.{u} := by
  intro F _ _ _ _ G _ P hP L hL hper x r hfg X hX hdeg
  obtain ⟨Z, hnil, hZX⟩ := hdeg
  have hZ : Z ∈ L.lieFiltrationReal x r := by
    rw [← sub_add_cancel Z X]
    exact (L.lieFiltrationReal x r).add_mem (L.lieFiltrationPlusReal_le hper x r hZX) hX
  obtain ⟨c, hc, hxc⟩ := hP.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
    |>.exists_regularPoint_closure x
  obtain ⟨p, hp, ν, hν⟩ := parahoricContractionInApartment F G P hP c x hc hxc Z hnil
  have hpfix : p • P.apartmentMap x = P.apartmentMap x :=
    (P.toValuationBuildingData.mem_compactStabilizer.1
      (P.parahoricAt_le_compactStabilizer hP.topologyCompatible x hp)).2
  have hreal : (L.lieFiltrationReal x r).map (GenericLie.adjoint 𝒪[F] p) =
      L.lieFiltrationReal x r := by
    simpa only [hpfix, lieFiltrationOnBuilding_apartmentMap] using
      (map_adjoint_lieFiltrationOnBuilding hL p (P.apartmentMap x) r)
  have hplus : (L.lieFiltrationPlusReal x r).map (GenericLie.adjoint 𝒪[F] p) =
      L.lieFiltrationPlusReal x r := by
    simpa only [hpfix, lieFiltrationPlusOnBuilding_apartmentMap] using
      (map_adjoint_lieFiltrationPlusOnBuilding hL p (P.apartmentMap x) r)
  have hpZ : GenericLie.adjoint 𝒪[F] p Z ∈ L.lieFiltrationReal x r :=
    hreal ▸ Submodule.mem_map.2 ⟨Z, hZ, rfl⟩
  let v : TranslationSpace P.i := Submodule.Quotient.mk ((1 : ℝ) ⊗ₜ[ℤ] ν)
  let t : ℝ := shiftedIndex r
  have hsupport := lieRootSupportOfApartmentCocharacter F G P L x ν r _ hpZ hν
  have hroot_le :
      (⨆ (ψ : P.affineRoots) (_ : t ≤ ψ.1 x) (_ : 0 < ψ.1.linear v), L.affineRootLie ψ) ≤
        ⨆ (ψ : P.affineRoots) (_ : t < ψ.1 x ∨ (t = ψ.1 x ∧ 0 < ψ.1.linear v)),
          L.affineRootLie ψ := by
    refine iSup₂_le fun ψ hψ => iSup_le fun hpos => le_iSup_of_le ψ ?_
    have hgood : t < ψ.1 x ∨ (t = ψ.1 x ∧ 0 < ψ.1.linear v) :=
      (lt_or_eq_of_le hψ).elim Or.inl (fun h => Or.inr ⟨h, hpos⟩)
    exact le_iSup (fun _ => L.affineRootLie ψ) hgood
  obtain ⟨δ, hδ, hpromote⟩ :=
    lieCosetPromotionOfPositiveRootSupport F G P L hper x v r (GenericLie.adjoint 𝒪[F] p Z)
      hfg (fun a ha => hroot_le (hsupport a ha))
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  obtain ⟨s, hrs, hcoset⟩ := hpromote ε hε hεδ
  refine ⟨p⁻¹ • P.apartmentMap (ε • v +ᵥ x), s, hrs, ?_⟩
  intro Y hY
  have hpY : GenericLie.adjoint 𝒪[F] p Y - GenericLie.adjoint 𝒪[F] p Z ∈
      L.lieFiltrationPlusReal x r := by
    rw [← map_sub, ← hplus]
    refine Submodule.mem_map.2 ⟨Y - Z, ?_, rfl⟩
    simpa only [sub_sub_sub_cancel_right] using (L.lieFiltrationPlusReal x r).sub_mem hY hZX
  rw [lieFiltrationOnBuilding_smul_apartmentMap]
  refine Submodule.mem_map.2 ⟨_, hcoset _ hpY, ?_⟩
  rw [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one]

end Langlands.Geometry.Building
