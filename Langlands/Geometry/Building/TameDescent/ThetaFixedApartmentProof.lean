import Langlands.Geometry.Building.TameDescent.ThetaFixedApartmentStatement
import Langlands.Geometry.Building.TameDescent.ThetaCommonFixedPoint
import Langlands.Geometry.Building.TameDescent.ThetaFixedDisplacement
import Langlands.Geometry.Building.TameDescent.UnramifiedNormalizerAffine

/-! # The fixed apartment of a maximal split torus over the maximal unramified field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable Langlands.Geometry.Building.MaximalUnramified

namespace Langlands.Geometry.Building

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4400000 in
/-- The common fixed points form the affine slice of the maximal split torus.
A base point chosen by Weyl averaging gives normalizer equivariance. -/
theorem thetaFixedApartment : ThetaFixedApartmentStatement.{u} := by
  classical
  intro F _ _ _ _ H _ hH Θ _ _ hΘ θ C c hc G _ j hj hG hcentral BH BG ρ hρ
  let K := inertiaFixedField F
  let φ := j ≫ c
  let s := BG.i ≫ φ
  let : Mono φ.hom.hom := hc.mono_open_comp hj
  have hs : IsSplitSubtorus s := isSplitSubtorus_comp_mono hH φ BG.isMaximalSplitTorus.1
  obtain ⟨h, f, x, hf, hx⟩ := thetaCommonFixedPoint BH θ ρ hρ C c hc BG.S (BG.i ≫ j)
    (by rw [Category.assoc]; exact hs)
  simp only [Category.assoc] at hf
  obtain ⟨L, hL, hLinj⟩ := fixedApartmentLinear K G H hG hH φ hcentral BG.S BH.S BG.i BH.i
    BG.isMaximalSplitTorus BH.isMaximalSplitTorus h f hf
  let P (v : TranslationSpace BG.i) := BH.translatedApartmentMap h (L v +ᵥ x)
  have hQ (w : V BG.S) : P (Submodule.Quotient.mk w) = BH.translatedApartmentMap h
      ((Submodule.Quotient.mk (cocharacterMapReal f w) : TranslationSpace BH.i) +ᵥ x) := by
    change BH.translatedApartmentMap h (L (Submodule.Quotient.mk w) +ᵥ x) = _
    exact congrArg (fun u : TranslationSpace BH.i => BH.translatedApartmentMap h (u +ᵥ x))
      (LinearMap.congr_fun hL w)
  let U := characterValuationKernel (valuation F) BG.S.toGrp
  let Y : Set BH.ReducedBuilding := {y | (∀ t, ρ t y = y) ∧
    ∀ z ∈ U, rationalPoints.map s z • y = y}
  have hsθ (t : Θ) : s ≫ (θ t).asIso.hom = s := by
    simpa only [s, φ, Category.assoc] using hc.comp_fixed (BG.i ≫ j) t
  have hPY (v : TranslationSpace BG.i) : P v ∈ Y := by
    constructor
    · induction v using Submodule.Quotient.induction_on with
      | H w =>
        rw [hQ]
        exact thetaFixedSlice s hsθ hρ h f hf x hx w
    · intro z hz
      exact unit_smul_translatedApartmentMap BH hf hz (L v +ᵥ x)
  let π := baseUniformizerUnit F
  have hπ : IntegerValuation.order (valuation F) π = 1 := order_baseUniformizerUnit F
  have hY (y : BH.ReducedBuilding) (hy : y ∈ Y) : y ∈ Set.range P := by
    obtain ⟨g, f', a, b, hf', ha, hb⟩ := exists_translatedApartment_of_unitFixed_pair BH s hs
      (BH.translatedApartmentMap h x) y (fun z hz => unit_smul_translatedApartmentMap BH hf hz x) hy.2
    have haθ (t : Θ) : ρ t (BH.translatedApartmentMap g a) = BH.translatedApartmentMap g a := by
      rw [ha]
      exact hx t
    have hbθ (t : Θ) : ρ t (BH.translatedApartmentMap g b) = BH.translatedApartmentMap g b := by
      rw [hb]
      exact hy.1 t
    obtain ⟨w, hw⟩ := thetaFixedDisplacement Θ hΘ θ C c hc G j hj hG BH BG ρ hρ g f' hf' a b haθ hbθ
    have hmap : rationalPoints.map (Iso.refl H).hom = MonoidHom.id (rationalPoints H) := by
      apply MonoidHom.ext
      intro z
      change rationalPoints.map (𝟙 H) z = z
      simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    have hChart := KPApartmentData.IsChartIso.refl BH.apartment
    rw [← hmap] at hChart
    have hf'' : CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom = s ≫ (Iso.refl H).hom := by
      rw [hf]
      change s = s ≫ 𝟙 H
      rw [Category.comp_id]
    have he := BH.chartCocharacterAction (Iso.refl H) 1 (AffineEquiv.refl ℝ _) (Equiv.refl _)
      hChart BG.S s g h f' f hf' hf'' π hπ a x ha w
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [hQ, ← he]
    change BH.translatedApartmentMap g
      ((Submodule.Quotient.mk (cocharacterMapReal f' w) : TranslationSpace BH.i) +ᵥ a) = y
    rw [hw, vsub_vadd, hb]
  have hconj (n : normalizerPoints BG.i) :
      s ≫ (H.innerIso (rationalPoints.map φ (n : rationalPoints G))).hom =
        CommGroupScheme.groupHom (normalizingAut BG.i n).hom ≫ s := by
    have hn : BG.i ≫ (G.innerIso (n : rationalPoints G)).hom =
        CommGroupScheme.groupHom (normalizingAut BG.i n).hom ≫ BG.i :=
      isNormalizingPoint_normalizingAut BG.i n
    calc
      s ≫ (H.innerIso (rationalPoints.map φ (n : rationalPoints G))).hom =
          (BG.i ≫ (G.innerIso (n : rationalPoints G)).hom) ≫ φ := by
        simp only [s, Category.assoc]
        rw [innerIso_hom_comp φ (n : rationalPoints G)]
        rfl
      _ = _ := by rw [hn, Category.assoc]
  have hNY (n : normalizerPoints BG.i) (y : BH.ReducedBuilding) (hy : y ∈ Y) :
      rationalPoints.map φ (n : rationalPoints G) • y ∈ Y := by
    constructor
    · intro t
      change ρ t (rationalPoints.map (j ≫ c) (n : rationalPoints G) • y) = _
      rw [hρ.map_smul_of_fixedPointRepresentation hc j, hy.1 t]
    · intro z hz
      let nH := rationalPoints.map φ (n : rationalPoints G)
      let σ := normalizingAut BG.i n
      let z' := rationalPoints.map (CommGroupScheme.groupHom σ.inv) z
      have hz' : z' ∈ U := IntegerValuation.map_mem_characterValuationKernel (valuation F) _ hz
      have hzz : rationalPoints.map (CommGroupScheme.groupHom σ.hom) z' = z := by
        change rationalPoints.map (CommGroupScheme.groupHom σ.hom)
          (rationalPoints.map (CommGroupScheme.groupHom σ.inv) z) = z
        rw [← rationalPoints.map_comp_apply, ← ValuationBuildingData.groupHom_comp', Iso.inv_hom_id]
        change rationalPoints.map (𝟙 BG.S.toGrp) z = z
        simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
      have hnz : rationalPoints.map s z = nH * rationalPoints.map s z' * nH⁻¹ := by
        have he := congrArg (fun q : BG.S.toGrp ⟶ H => rationalPoints.map q z') (hconj n)
        change rationalPoints.map (s ≫ (H.innerIso nH).hom) z' =
          rationalPoints.map (CommGroupScheme.groupHom σ.hom ≫ s) z' at he
        rw [rationalPoints.map_comp_apply s (H.innerIso nH).hom,
          rationalPoints.map_comp_apply (CommGroupScheme.groupHom σ.hom) s, hzz,
          rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at he
        exact he.symm
      change rationalPoints.map s z • nH • y = nH • y
      rw [hnz, mul_smul, mul_smul, inv_smul_smul, hy.2 z' hz']
  have hP0 : P 0 = BH.translatedApartmentMap h x := by simp only [P, map_zero, zero_vadd]
  have hMove (n : normalizerPoints BG.i) :
      ∃ d : TranslationSpace BG.i, P d = rationalPoints.map φ (n : rationalPoints G) • P 0 :=
    hY _ (hNY n _ (hPY 0))
  choose D hD using hMove
  have haction (n : normalizerPoints BG.i) (v : TranslationSpace BG.i) :
      rationalPoints.map φ (n : rationalPoints G) • P v =
        P (D n + translationAction BG.i n v) := by
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      let nH := rationalPoints.map φ (n : rationalPoints G)
      let σ := normalizingAut BG.i n
      have hfσ : CommGroupScheme.groupHom (σ.hom ≫ f) ≫ BH.i ≫ (H.innerIso h).hom =
          s ≫ (H.innerIso nH).hom := by
        rw [ValuationBuildingData.groupHom_comp']
        simp only [Category.assoc]
        rw [hf]
        exact (hconj n).symm
      have hChart := KPApartmentData.IsChartIso.smul BH.apartment nH
      rw [← rationalPoints_map_innerIso] at hChart
      have hbase : (MulAction.toPerm nH) (BH.translatedApartmentMap h x) =
          BH.translatedApartmentMap h (L (D n) +ᵥ x) := by
        rw [MulAction.toPerm_apply, ← hP0]
        exact (hD n).symm
      have hw' : ∀ u : V BG.S, cocharacterMapReal (σ.hom ≫ f) u = cocharacterMapReal f (n • u) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul r b =>
          change cocharacterMapReal (σ.hom ≫ f) (r ⊗ₜ[ℤ] b) =
            cocharacterMapReal f (normalizerAction BG.i n (r ⊗ₜ[ℤ] b))
          rw [normalizerAction_tmul, cocharacterMapReal_tmul, cocharacterMapReal_tmul, Category.assoc]
        | add a b ha hb => rw [map_add, smul_add, map_add, ha, hb]
      have hw := hw' w
      have he := BH.chartCocharacterAction (H.innerIso nH) nH (AffineEquiv.refl ℝ _)
        (MulAction.toPerm nH) hChart BG.S s h h f (σ.hom ≫ f) hf hfσ π hπ x (L (D n) +ᵥ x) hbase w
      have hLw := LinearMap.congr_fun hL (n • w)
      change L (Submodule.Quotient.mk (n • w)) = Submodule.Quotient.mk (cocharacterMapReal f (n • w)) at hLw
      rw [hQ, translationAction_mk]
      rw [MulAction.toPerm_apply, hw, ← hLw, vadd_vadd, add_comm, ← map_add] at he
      exact he
  obtain ⟨a, ha, hInj, hEq, hRange⟩ := unramifiedNormalizerAffine BG BH φ h f x L hf hL hLinj D haction
  refine ⟨h, f, a, hf, ?_, hInj, hEq, ?_, ?_⟩
  · rw [ha]
    exact hL
  · intro y t
    have hy : BH.translatedApartmentMap h (a y) ∈ Set.range P := by
      rw [← hRange]
      exact ⟨y, rfl⟩
    obtain ⟨v, hv⟩ := hy
    rw [← hv]
    exact (hPY v).1 t
  · intro y hyθ hyU
    have hy := hY y ⟨hyθ, hyU⟩
    rw [← hRange] at hy
    exact hy

end Langlands.Geometry.Building
