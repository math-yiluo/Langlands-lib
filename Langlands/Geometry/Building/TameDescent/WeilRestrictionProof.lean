import Langlands.Geometry.Building.TameDescent.WeilRestrictionCompatibility
import Langlands.Geometry.Building.FullValidity.DatumTransport.Base
import Langlands.Geometry.Building.OmegaCompatibleApartmentUniquenessProof
import Langlands.Geometry.Building.ValuationBuildingChartIsoTransport
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # The building of a Weil restriction (KP Proposition 9.11.1(1)) -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Pointwise ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open KPApartmentData

section BuildingComparison

variable {k l : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  (B : ValuationBuildingData H) (C : ValuationBuildingData G)

private theorem isEquivariantBuildingIso_of_scaledChart
    (θ : rationalPoints H ≃* rationalPoints G) (c : rationalPoints G)
    (a : B.Apartment ≃ᵃ[ℝ] C.Apartment) (Φ : B.ReducedBuilding ≃ C.ReducedBuilding)
    (hΦ : ∀ g x, Φ (B.translatedApartmentMap g x) = C.translatedApartmentMap (θ g * c) (a x))
    (hfacet : ∀ X, AffineRootSystem.IsFacet C.affineRoots (a '' X) ↔
      AffineRootSystem.IsFacet B.affineRoots X) :
    B.IsEquivariantBuildingIso C θ.toMonoidHom Φ := by
  have hlabel (h : rationalPoints G) : ∃ g : rationalPoints H, θ g * c = h := by
    obtain ⟨g, hg⟩ := θ.surjective (h * c⁻¹)
    exact ⟨g, by rw [hg, inv_mul_cancel_right]⟩
  have himage (g : rationalPoints H) (X : Set B.Apartment) :
      Φ '' (B.translatedApartmentMap g '' X) = C.translatedApartmentMap (θ g * c) '' (a '' X) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => hΦ g x
  have hapt (g : rationalPoints H) :
      Φ '' (g • B.apartmentImage) = (θ g * c) • C.apartmentImage := by
    rw [← B.range_translatedApartmentMap, ← C.range_translatedApartmentMap,
      ← Set.image_univ, himage, Set.image_univ_of_surjective a.surjective, Set.image_univ]
  refine ⟨⟨fun Y => ?_, fun Y => ?_, fun g => ⟨θ g * c, a, hΦ g⟩⟩, fun g y => ?_⟩
  · constructor
    · rintro ⟨h, X, hX, hY⟩
      obtain ⟨g, hg⟩ := hlabel h
      have ha : a '' (a.symm '' X) = X := a.toEquiv.image_symm_image X
      refine ⟨g, a.symm '' X, (hfacet _).1 (ha.symm ▸ hX), Φ.injective.image_injective ?_⟩
      change Φ '' Y = Φ '' (B.translatedApartmentMap g '' (a.symm '' X))
      rw [hY, himage, hg, ha]
      rfl
    · rintro ⟨g, X, hX, rfl⟩
      exact ⟨θ g * c, a '' X, (hfacet X).2 hX, himage g X⟩
  · constructor
    · rintro ⟨h, hY⟩
      obtain ⟨g, hg⟩ := hlabel h
      refine ⟨g, Φ.injective.image_injective ?_⟩
      rw [hY, hapt, hg]
    · rintro ⟨g, rfl⟩
      exact ⟨θ g * c, hapt g⟩
  · obtain ⟨g', x, rfl⟩ := B.exists_smul_apartmentMap y
    change Φ (g • (g' • B.apartmentMap x)) = θ g • Φ (g' • B.apartmentMap x)
    rw [smul_smul]
    change Φ (B.translatedApartmentMap (g * g') x) = θ g • Φ (B.translatedApartmentMap g' x)
    rw [hΦ, hΦ, map_mul, mul_assoc, C.translatedApartmentMap_mul]

private theorem exists_scaledBuildingComparison
    {T : CommGroupScheme (Spec (CommRingCat.of l))} {j : T.toGrp ⟶ G}
    [Mono j.hom.hom.left]
    (E : RootValuationTransport B.i j) (d : ℝ) (hd : 0 < d)
    (t : rationalPoints G) (σ : T ≅ C.S)
    (hσ : j ≫ (G.innerIso t).hom = CommGroupScheme.groupHom σ.hom ≫ C.i)
    (hS : ∀ ψ, IsSplitTorusCompatible j (localFieldOrder l) ψ →
      IsSplitTorusCompatible B.i (localFieldOrder k) (E.pullback d hd ψ))
    (hZ : ∀ (Z : CentralizerDatum j) ψ, IsCentralizerCompatible j Z.j Z.s Z.bijective ψ →
      IsCentralizerCompatible B.i B.centralizer.j B.centralizer.s B.centralizer.bijective
        (E.pullback d hd ψ)) :
    ∃ (a : B.Apartment ≃ᵃ[ℝ] C.Apartment) (Φ : B.ReducedBuilding ≃ C.ReducedBuilding),
      B.IsEquivariantBuildingIso C E.points.toMonoidHom Φ ∧
      a.toAffineMap.linear.comp (rootAnnihilator B.i).mkQ =
        d • (rootAnnihilator C.i).mkQ.comp ((cocharacterMapReal σ.hom).comp E.cochars.toLinearMap) ∧
      ∀ g x, Φ (B.translatedApartmentMap g x) =
        C.translatedApartmentMap (E.points g * t⁻¹) (a x) := by
  let Q := G.innerIso t
  let hs := torusTransport_inverse_square σ Q hσ
  let Z := C.centralizer.basedTransport σ.symm Q.symm hs
  let D := C.apartment.transport σ.symm Q.symm hs
  have hD : D.IsOmegaCompatible Z :=
    C.isOmegaCompatible.transport_basedIso C.centralizer Z σ.symm Q.symm hs
  have hω : ∀ ψ ∈ D.carrier, IsSplitTorusCompatible B.i (localFieldOrder k) (E.pullback d hd ψ) :=
    fun _ hψ => hS _ (D.isSplitTorusCompatible_of_mem hψ)
  let P := E.apartment d hd D hω
  have hP : P.IsOmegaCompatible B.centralizer := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hZ Z ψ (hD ψ hψ)
  have hPB : P = B.apartment :=
    omegaCompatibleApartmentUniqueness k H B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
      B.centralizer P B.apartment hP B.isOmegaCompatible
  obtain ⟨a₁, Φ₁, hlin, hΦ₁, hfac₁⟩ := E.exists_buildingEquiv_of_eq d hd D hω hPB
  obtain ⟨x₀, hx₀⟩ := (D.transport_eq_iff_exists_mem σ Q hσ C.apartment).1
    (transport_transport_symm σ Q hσ C.apartment)
  let a₂ := D.apartmentTransportAffineEquivOfMem σ Q hσ C.apartment x₀ hx₀
  let Φ₂ := D.reducedBuildingTransportEquivOfMem σ Q hσ C.apartment x₀ hx₀
  have hΦ₂ := isChartIso_reducedBuildingTransportEquivOfMem σ Q hσ D C.apartment x₀ hx₀
  let a := a₁.trans a₂
  let Φ := (Φ₁.trans Φ₂).trans (MulAction.toPerm t⁻¹)
  have hchart (g : rationalPoints H) (x : B.Apartment) :
      Φ (B.translatedApartmentMap g x) = C.translatedApartmentMap (E.points g * t⁻¹) (a x) := by
    change t⁻¹ • Φ₂ (Φ₁ (g • B.apartmentMap x)) = (E.points g * t⁻¹) • C.apartmentMap (a₂ (a₁ x))
    rw [hΦ₁, hΦ₂.map_smul_apartmentMap, mul_one]
    change t⁻¹ • (rationalPoints.map (G.innerIso t).hom (E.points g) •
        C.apartmentMap (a₂ (a₁ x))) = (E.points g * t⁻¹) • C.apartmentMap (a₂ (a₁ x))
    rw [smul_smul t⁻¹ (rationalPoints.map (G.innerIso t).hom (E.points g)),
      rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_assoc t,
      inv_mul_cancel_left]
  have hfac (X : Set B.Apartment) :
      AffineRootSystem.IsFacet C.affineRoots (a '' X) ↔
        AffineRootSystem.IsFacet B.affineRoots X := by
    have hX : a '' X = a₂ '' (a₁ '' X) := by rw [Set.image_image]; rfl
    rw [hX, AffineRootSystem.isFacet_image_iff_of_transportedRoots_eq a₂ hΦ₂.transportedRoots_eq,
      hfac₁]
  refine ⟨a, Φ, isEquivariantBuildingIso_of_scaledChart B C E.points t⁻¹ a Φ hchart hfac, ?_, hchart⟩
  have hcochar (v : V T) : cocharacterRealCongr σ v = cocharacterMapReal σ.hom v := by
    induction v using TensorProduct.inductionOn with
    | tmul r v => rw [cocharacterRealCongr_tmul, cocharacterMapReal_tmul]
    | add v w hv hw => rw [map_add, map_add, hv, hw]
  apply LinearMap.ext
  intro v
  change a₂.linear (a₁.linear (Submodule.Quotient.mk v)) =
    d • (rootAnnihilator C.i).mkQ (cocharacterMapReal σ.hom (E.cochars v))
  rw [hlin, E.translationEquiv_mk, show a₂.linear = translationSpaceTransportEquiv σ Q hσ from
    D.apartmentTransportAffineEquivOfMem_linear σ Q hσ C.apartment x₀ hx₀,
    translationSpaceTransportEquiv_mk, map_smul, hcochar]
  exact map_smul (rootAnnihilator C.i).mkQ d _

end BuildingComparison

section WeilComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2048

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
    (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of l))}

private theorem weil_conjugate_torus_square
    (i : S.toGrp ⟶ weilRestriction k l G) (j : T.toGrp ⟶ G)
    (t : rationalPoints G) (f : (CommGroupScheme.baseChange (baseMap k l)).obj S ⟶ T)
    (hf : weilEvaluatedTorus k l G i ≫ (G.innerIso t).hom = CommGroupScheme.groupHom f ≫ j)
    (g : rationalPoints (weilRestriction k l G)) :
    CommGroupScheme.groupHom f ≫ j ≫ (G.innerIso (weilRationalPointsEquiv k l G g * t⁻¹)).hom =
      (GroupScheme.baseChange (baseMap k l)).map
        (i ≫ ((weilRestriction k l G).innerIso g).hom) ≫ weilEvaluation k l G := by
  rw [Functor.map_comp, Category.assoc, weilEvaluation_innerIso,
    ← Category.assoc (CommGroupScheme.groupHom f), ← hf, Category.assoc,
    ← G.innerIso_mul_hom, inv_mul_cancel_right]
  rfl

end WeilComparison

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- **KP Proposition 9.11.1(1).** The reduced building of the Weil restriction
identifies with the reduced building over the extension field. The derivative
in the matched apartment charts is the ramification index times base change
on the reduced cocharacter spaces. -/
theorem weilRestrictionBuilding : WeilRestrictionBuildingStatement.{u} := by
  intro 𝔅 _ _ k _ _ _ _ l _ _ _ _ _ _ _ hv e he G _ hG
  have := hG.smooth
  let B := 𝔅.weilBuildingData k l G hG
  let C := 𝔅.buildingData l G hG
  let T := (CommGroupScheme.baseChange (baseMap k l)).obj B.S
  let j : T.toGrp ⟶ G := weilEvaluatedTorus k l G B.i
  have hj : IsMaximalSplitTorus j :=
    isMaximalSplitTorus_weilEvaluatedTorus k l G hG B.i B.isMaximalSplitTorus
  have hjMono := mono_of_isMaximalSplitTorus hj
  obtain ⟨t, torusIso, hTorusIso⟩ :=
    (maximalSplitTorusConjugacy l G hG).1 T C.S j C.i hj C.isMaximalSplitTorus
  let σ : T ≅ C.S :=
    { hom := Additive.ofMul torusIso.hom
      inv := Additive.ofMul torusIso.inv
      hom_inv_id := congrArg Additive.ofMul torusIso.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul torusIso.inv_hom_id }
  have hσ : j ≫ (G.innerIso t).hom = CommGroupScheme.groupHom σ.hom ≫ C.i := hTorusIso
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let E : RootValuationTransport B.i j := weilRootValuationTransport k l G B.i hS
  have he₀ := weilRamificationIndex_pos k l hv he
  obtain ⟨a, Φ, hΦ, ha, hchart⟩ := exists_scaledBuildingComparison B C E e he₀ t σ hσ
    (fun _ => weilPullback_isSplitTorusCompatible k l G B.i hS he he₀)
    (fun Z _ => weilPullback_isCentralizerCompatible k l G B.i hS he he₀ B.centralizer Z hv)
  refine ⟨Φ, hΦ, fun g => ⟨weilRationalPointsEquiv k l G g * t⁻¹, σ.hom, a.toAffineMap,
    weil_conjugate_torus_square k l G B.i C.i t σ.hom hσ g, hchart g, ha⟩⟩

end Langlands.Geometry.Building
