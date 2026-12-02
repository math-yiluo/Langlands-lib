import Langlands.Geometry.Building.Admissible.CompositionProof
import Langlands.Geometry.Building.Admissible.LeviFactorizationStatement
import Langlands.Geometry.Building.Admissible.LeviPullback
import Langlands.Geometry.Building.Admissible.LeviTranslationUniqueness
import Langlands.Geometry.Building.CommonApartmentConstruction
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Proof of factorization of admissible embeddings through the centralizer of the split component -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Proposition 14.3.1: admissible embeddings factor uniquely through the
centralizer of the source's split component. -/
theorem admissibleLeviFactorization :
    AdmissibleLeviFactorizationStatement.{u} := by
  intro 𝔅 hvalid F _ _ _ _ G H M _ _ _ hG hH hM e hec A aG haG m hm eM he
  let BG := 𝔅.buildingData F G hG
  let BH := 𝔅.buildingData F H hH
  let BM := 𝔅.buildingData F M hM
  constructor
  · intro ϕ ψ hϕ hψ
    rw [← he]
    exact (admissibleComposition F G M H BG BM BH eM m).1 _ ψ hϕ.enlarged hψ
  · intro θ hθ
    have hGvalid := hvalid F G hG
    have hMvalid := hvalid F M hM
    have hHvalid := hvalid F H hH
    have hcommonG : ∀ x : BG.ReducedBuilding, BG.HasCommonApartmentWith x :=
      (𝔅.datum F G hG).realization.hasCommonApartmentWith_of_isBuilding hGvalid.isBuilding
    have hcommonM : ∀ x : BM.ReducedBuilding, BM.HasCommonApartmentWith x :=
      (𝔅.datum F M hM).realization.hasCommonApartmentWith_of_isBuilding hMvalid.isBuilding
    have hMinj : Function.Injective BM.apartmentMap :=
      hMvalid.affineRootSystem.compatibleApartmentFacets.injective
    have hHinj : Function.Injective BH.apartmentMap :=
      hHvalid.affineRootSystem.compatibleApartmentFacets.injective
    have hMtrans := enlargedTranslation_bijective _ hMvalid.affineStructure
    have hHtrans := enlargedTranslation_bijective _ hHvalid.affineStructure
    have ha : IsSplitSubtorus (aG ≫ e) :=
      ⟨haG.isCentralSplitTorus.isSplitSubtorus.1, haG.isCentralSplitTorus.isSplitSubtorus.2.comp hec⟩
    let : Smooth H.X.hom := hH.smooth
    have hmc := ha.1.isClosedSubgroup_torusCentralizer (aG ≫ e) hm
    have hmax := isMaximalSplitTorus_levi BM ha hm hmc
    have hm' : (torusCentralizer (aG ≫ eM ≫ m)).IsRepresentedBy m := by
      rw [he]
      exact hm
    obtain ⟨ψ, hψ⟩ := exists_isAdmissibleEnlargedMap_torusCentralizer BM BH
      hMvalid.affineStructure hHvalid.affineStructure ha hm hmc
    have hψinj := hψ.injective_of_isMaximalSplitTorus hmax hMtrans.2 hHtrans hHinj hcommonM
    have hθ' : IsAdmissibleEnlargedMap BG BH (eM ≫ m) θ := he.symm ▸ hθ
    obtain ⟨ρ, hρ, hρθ⟩ := exists_isAdmissibleEnlargedMap_pullback haG hm' hmc hθ' hψ hψinj
      hmax hMtrans.2 hHtrans
    have hcent : IsCentral (aG ≫ eM) := by
      apply isCentral_torusCentralizerLift hm
      rw [Category.assoc, he]
    let T := (𝔅.datum F G hG).splitting
    have hT : BG.SatisfiesAffineApartmentAxiom T := hGvalid.affineStructure
    obtain ⟨q, hq⟩ := haG.exists_factor hT.isSplitComponent.isCentralSplitTorus.isSplitSubtorus.1
      hT.isSplitComponent.isCentralSplitTorus.2
    have hc : IsCentral (CommGroupScheme.groupHom T.a ≫ BG.i ≫ eM) := by
      rw [← Category.assoc, ← hq, Category.assoc]
      exact hcent.comp q
    obtain ⟨hρfst, hϕ⟩ := hρ.reduced hT hc hMinj
    obtain ⟨x⟩ := (inferInstance : Nonempty BG.Apartment)
    let x₀ := BG.apartmentMap x
    let w := (ρ (x₀, 0)).2
    let ϕ : BG.ReducedBuilding → BM.ReducedBuilding := fun y => (ρ (y, 0)).1
    let ψ₀ : BM.EnlargedBuilding → BH.EnlargedBuilding := fun z => ψ (BM.centralTranslate w z)
    have hψ₀ : IsAdmissibleEnlargedMap BM BH m ψ₀ := hψ.comp_centralTranslate w
    have hψ₀inj := hψ₀.injective_of_isMaximalSplitTorus hmax hMtrans.2 hHtrans hHinj hcommonM
    have hfactor (z : BG.EnlargedBuilding) : θ z = ψ₀ (ϕ z.1, centralFactorMap eM z.2) := by
      rw [← hρθ z]
      exact congrArg ψ (Prod.ext (hρfst z) (hρ.central_coordinate hT hcommonG x₀ z))
    refine ⟨(ϕ, ψ₀), ⟨hϕ, hψ₀, hfactor⟩, ?_⟩
    rintro ⟨ϕ', ψ'⟩ ⟨_, hψ', hfactor'⟩
    change IsAdmissibleEnlargedMap BM BH m ψ' at hψ'
    obtain ⟨d, hd⟩ := hψ₀.exists_eq_comp_centralTranslate hψ' hmax hMtrans.2 hHtrans hMinj hψ₀inj
    have heq (y : BG.ReducedBuilding) : (ϕ' y, d) = (ϕ y, (0 : CentralFactor M)) := by
      apply hψ₀inj
      have hxy : ψ' (ϕ' y, centralFactorMap eM 0) = ψ₀ (ϕ y, centralFactorMap eM 0) :=
        (hfactor' (y, 0)).symm.trans (hfactor (y, 0))
      rw [hd, map_zero] at hxy
      simpa only [centralTranslate, zero_add] using hxy
    have hd₀ : d = 0 := congrArg Prod.snd (heq x₀)
    have hψeq : ψ' = ψ₀ := funext fun z => by rw [hd, hd₀, BM.centralTranslate_zero]
    exact Prod.ext (funext fun y => congrArg Prod.fst (heq y)) hψeq

end Langlands.Geometry.Building
