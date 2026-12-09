import Langlands.Geometry.Building.UnramifiedDepth.Finite.QuotientDescent
import Langlands.Geometry.Building.KPMoyPrasadLieClassDescent
import Langlands.Geometry.Building.KPMoyPrasadGaloisTransport
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGaloisInvariance
import Langlands.Geometry.Building.KPMoyPrasadProductLift
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransportProof
import Langlands.GroupScheme.UnramifiedIntegralCosetDescentRational

/-! # Descent of the ambient unramified Moy–Prasad homomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.ParahoricBuildingData

universe u

set_option quotPrecheck false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "H" => baseChanged F K G
local notation "L" => P.unramifiedApartmentLift.2
local notation "J" => (L).buildingData.minimalCongruentMoyPrasad (L).centralizer_isTorus ((L).e x)
local notation "V" => (L).buildingData.moyPrasadDepthLie (L).centralizer_isTorus ((L).e x)

private local instance : IsAffineHom (H).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Galois-equivariant ambient comparisons with the prescribed kernel descend to the base
field. The descended comparison and the upper one agree on extended points and Lie classes. -/
theorem exists_baseMoyPrasadHom_of_galois {r s : ℝ≥0} (hrs : r ≤ s)
    (φK : (L).buildingData.UnramifiedMoyPrasadHom (L).centralizer_isTorus ((L).e x) r s)
    (hsurj : Function.Surjective φK)
    (hker : φK.ker = (J s).subgroupOf (J r))
    (hgal : ∀ σ : K ≃ₐ[F] K,
      MoyPrasadHom.Commutes (rationalConjugate F K G σ).toMonoidHom
        (genericLieGaloisMap G σ) φK φK) :
    ∃ φ : P.BaseMoyPrasadHom hG hP h x r s,
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf (P.minimalCongruentMoyPrasad h x r) ∧
      MoyPrasadHom.Commutes (rationalExtend F K G) (GenericLie.baseChangeMap ↥𝒪[F] O K G) φ φK := by
  let f := rationalExtend F K G
  let d := GenericLie.baseChangeMap ↥𝒪[F] O K G
  have hJ (v : ℝ≥0) (g : rationalPoints G) :
      f g ∈ J v ↔ g ∈ P.minimalCongruentMoyPrasad h x v :=
    P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x moyPrasadUnramifiedLiftTransport L v g
  have hV (v : ℝ≥0) (X : GenericLie ↥𝒪[F] G) :
      d X ∈ V v ↔ X ∈ P.moyPrasadLie hG hP h x v :=
    P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x moyPrasadUnramifiedLiftTransport L v X
  have hf (v : ℝ≥0) (g : rationalPoints G) (hg : g ∈ P.minimalCongruentMoyPrasad h x v) :
      f g ∈ J v := (hJ v g).2 hg
  have hd (v : ℝ≥0) (X : GenericLie ↥𝒪[F] G)
      (hX : X ∈ (P.moyPrasadLie hG hP h x v).toAddSubgroup) :
      d X ∈ (V v).toAddSubgroup := (hV v X).2 hX
  have hVs : V s ≤ V r :=
    P.moyPrasadDepthLie_inLift_antitone hG hP h x moyPrasadUnramifiedLiftTransport L hrs
  let : LocallyOfFiniteType G.X.hom := by
    let : Smooth G.X.hom := P.isConnectedReductive.smooth
    infer_instance
  have hconjugate (σ : K ≃ₐ[F] K) (g : J r) (X : (V r).toAddSubgroup)
      (hX : φK g = Multiplicative.ofAdd (QuotientAddGroup.mk X)) :
      ∃ (hg : rationalConjugate F K G σ g ∈ J r)
        (hY : genericLieGaloisConjugate G σ X ∈ V r),
        φK ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hY⟩) := by
    have hg := (L).map_rationalConjugate_minimalCongruentMoyPrasad_le σ x r ⟨g, g.2, rfl⟩
    have hY := (L).genericLieGaloisConjugate_mem_moyPrasadDepthLie x r σ X.2
    exact ⟨hg, hY, hgal σ g ⟨_, hg⟩ rfl X ⟨_, hY⟩ (genericLieGaloisMap_apply G σ X).symm hX⟩
  -- The value at an extended point is a fixed Lie class.
  have hlift (g : P.minimalCongruentMoyPrasad h x r) :
      ∃ Y : (P.moyPrasadLie hG hP h x r).toAddSubgroup, φK ⟨f g, hf r g g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hd r Y Y.2⟩) := by
    let gK : J r := ⟨f g, hf r g g.2⟩
    obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (φK gK))
    have hX' : φK gK = Multiplicative.ofAdd (QuotientAddGroup.mk X) := hX.symm
    have hconj (σ : K ≃ₐ[F] K) :
        (genericLieGaloisConjugate G σ X : GenericLie O H) - X ∈ V s := by
      obtain ⟨hg', hXσ, he⟩ := hconjugate σ gK X hX'
      have hfix : (⟨rationalConjugate F K G σ gK, hg'⟩ : J r) = gK :=
        Subtype.ext (rationalConjugate_rationalExtend F K G σ g)
      rw [hfix] at he
      let Xσ : (V r).toAddSubgroup := ⟨_, hXσ⟩
      have he' : QuotientAddGroup.mk Xσ =
          (QuotientAddGroup.mk X : (V r).toAddSubgroup ⧸
            (V s).toAddSubgroup.addSubgroupOf (V r).toAddSubgroup) :=
        congrArg Multiplicative.toAdd (he.symm.trans hX')
      have he'' := (QuotientAddGroup.eq_iff_sub_mem).mp he'
      rwa [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub] at he''
    obtain ⟨Y, hY⟩ := exists_baseChange_sub_mem_of_conjugate_sub_mem_unramified G (V s) X hconj
    have hYr : d Y ∈ V r := by
      have hsum := (V r).add_mem (hVs hY) X.2
      rwa [sub_add_cancel] at hsum
    refine ⟨⟨Y, (hV r Y).1 hYr⟩, hX'.trans ?_⟩
    apply congrArg Multiplicative.ofAdd
    symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rwa [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]
  -- Surjectivity onto extended classes follows from descent of fixed point cosets.
  have hsurjDesc (Y : (P.moyPrasadLie hG hP h x r).toAddSubgroup) :
      ∃ g : P.minimalCongruentMoyPrasad h x r, φK ⟨f g, hf r g g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hd r Y Y.2⟩) := by
    obtain ⟨gK, hgK⟩ := hsurj (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hd r Y Y.2⟩))
    have hcoset (σ : K ≃ₐ[F] K) :
        (gK : rationalPoints H)⁻¹ * rationalConjugate F K G σ gK ∈ J s := by
      obtain ⟨hg', hY', he⟩ := hconjugate σ gK ⟨d Y, hd r Y Y.2⟩ hgK
      have he' : φK ⟨_, hg'⟩ = φK gK := by
        rw [he, hgK]
        exact congrArg (fun Z : (V r).toAddSubgroup => Multiplicative.ofAdd
          (QuotientAddGroup.mk Z : _ ⧸ (V s).toAddSubgroup.addSubgroupOf (V r).toAddSubgroup))
          (Subtype.ext (genericLieGaloisConjugate_baseChangeMap G σ Y))
      have hk : gK⁻¹ * ⟨_, hg'⟩ ∈ φK.ker := by
        rw [MonoidHom.mem_ker, φK.map_mul, φK.map_inv, he', inv_mul_cancel]
      rw [hker, Subgroup.mem_subgroupOf] at hk
      exact hk
    let Ms := P.moyPrasadModel hG hP h x s
    have hMs : Ms.baseChangeUnramified.integralPoints = J s :=
      P.moyPrasadModel_unramifiedIntegralPoints hG hP h x s
    have hconn : ConnectedSpace Ms.specialFibre.X.left :=
      Ms.hasConnectedSpecialFibre_of_geometricallyConnected
        (Ms.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
          (P.moyPrasadModel_hasGeometricallyConnectedFibres hG hP h x s))
    obtain ⟨k, hk, g₀, hg₀⟩ := Ms.hasRationalCosetRepresentatives_baseChangeUnramified
      (P.moyPrasadModel_isSmooth hG hP h x s) hconn gK (by rw [hMs]; exact hcoset)
    have hks : k ∈ J s := hMs ▸ hk
    have hkr : k ∈ J r := BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
      (L).buildingData (L).centralizer_isTorus ((L).e x) hrs hks
    have hg₀r : f g₀ ∈ J r := by
      change rationalExtend F K G g₀ ∈ J r
      rw [hg₀]
      exact (J r).mul_mem gK.2 hkr
    have hg₀mem : g₀ ∈ P.minimalCongruentMoyPrasad h x r := (hJ r g₀).1 hg₀r
    refine ⟨⟨g₀, hg₀mem⟩, ?_⟩
    have he : (⟨f g₀, hf r g₀ hg₀mem⟩ : J r) = gK * ⟨k, hkr⟩ := Subtype.ext hg₀
    have hk1 : φK ⟨k, hkr⟩ = 1 := by
      have hmem : (⟨k, hkr⟩ : J r) ∈ φK.ker := by
        rw [hker, Subgroup.mem_subgroupOf]
        exact hks
      exact hmem
    rw [he, φK.map_mul, hgK, hk1, mul_one]
  exact MoyPrasadHom.exists_commutes_of_representatives (hf r) (hd r) (hd s)
    (fun X _ => (hV s X).1) (fun g _ => hJ s g) φK hker hlift hsurjDesc

end Langlands.Geometry.Building.ParahoricBuildingData
