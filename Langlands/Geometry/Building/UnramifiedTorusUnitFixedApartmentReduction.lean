import Langlands.Geometry.Building.UnramifiedTorusUnitFixedApartmentStatement
import Langlands.Geometry.Building.UnramifiedFixedPointTransporterStatement
import Langlands.Geometry.Building.UnramifiedTwistedFixedTranslationStatement
import Langlands.Geometry.Building.UnramifiedSplitTranslationFixerStatement
import Langlands.Geometry.Building.MaximalUnramifiedApartmentInjective
import Langlands.Geometry.Building.UnramifiedGaloisFixedApartmentProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Reduction of KP Proposition 9.3.13 over `K` to three focused inputs -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- The split-centralizing transporter input, the twisted fixed-translation input and
the split-translation fixer input together imply the torus-unit fixed-apartment
statement (KP Proposition 9.3.13 over `K`). -/
def UnramifiedTorusUnitFixedApartmentReductionStatement : Prop :=
  UnramifiedFixedPointTransporterStatement.{u} →
    UnramifiedTwistedFixedTranslationStatement.{u} →
    UnramifiedSplitTranslationFixerStatement.{u} →
    UnramifiedTorusUnitFixedApartmentStatement.{u}

private theorem fixed_of_fixed_translate {M X Y : Type*} [Group M] [MulAction M Y]
    {j : X → Y} (hinj : Function.Injective j) {s : Y → Y} {h k : M} {x x' : X} {w : Y}
    (hmap : j x' = (h⁻¹ * k) • w) (hs : s (j x) = w)
    (hsemi : s (h • j x) = k • s (j x)) (hfixed : s (h • j x) = h • j x) : x' = x := by
  apply hinj
  rw [hmap, mul_smul, ← hs, ← hsemi, hfixed, inv_smul_smul]

private theorem fixed_vsub_of_affine_fixed {V P : Type*} [AddGroup V] [AddTorsor V P]
    {s t : P → P} {L M : V → V}
    (hs : ∀ v x, s (v +ᵥ x) = L v +ᵥ s x) (ht : ∀ v x, t (v +ᵥ x) = M v +ᵥ t x)
    {x₀ x₁ : P} (hx₀ : t (s x₀) = x₀) (hx₁ : t (s x₁) = x₁) :
    M (L (x₁ -ᵥ x₀)) = x₁ -ᵥ x₀ := by
  have hy := (congrArg (fun w => t (s w)) (vsub_vadd x₁ x₀)).trans hx₁
  change t (s ((x₁ -ᵥ x₀) +ᵥ x₀)) = x₁ at hy
  rw [hs, ht, hx₀] at hy
  exact vadd_right_cancel x₀ (hy.trans (vsub_vadd x₁ x₀).symm)

section FixedTranslation

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G)

variable [m : Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map i).hom.hom.left]
  {ω : Kˣ → ℝ}
  (D : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map i) ω)
  (hD : KPApartmentData.GaloisStable k K i D)

set_option maxHeartbeats 400000 in
/-- The difference between two points with coefficient-fixed translates is fixed by
semilinear transport twisted by the transporter. -/
private theorem fixed_vsub_of_coefficient_fixed_translates
    (hinj : Function.Injective D.apartmentMap)
    (h : rationalPoints (baseChanged k K G))
    (n : (K ≃ₐ[k] K) →
      normalizerPoints (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i))
    (hn : ∀ σ, (n σ : rationalPoints (baseChanged k K G)) = h⁻¹ * rationalConjugate k K G σ h)
    (x₀ x₁ : D.Apartment)
    (hx₀ : ∀ σ : K ≃ₐ[k] K,
      RootFunctionFamily.galoisAction k K T G σ x₀.val = x₀.val)
    (hfix₀ : h • D.apartmentMap x₀ = D.apartmentMap x₀)
    (y : D.ReducedBuilding)
    (hy : ∀ σ : K ≃ₐ[k] K, KPApartmentData.galoisQuotientAction k K i D hD σ y = y)
    (hx₁ : h • D.apartmentMap x₁ = y) :
    ∀ σ : K ≃ₐ[k] K,
      translationAction (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i) (n σ)
        (galoisTranslationAction k K i σ (x₁ -ᵥ x₀)) = x₁ -ᵥ x₀ := by
  intro σ
  let : MulAction
      (normalizerPoints (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i)) D.Apartment := inferInstance
  let : AddTorsor
      (TranslationSpace (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i)) D.Apartment := inferInstance
  let : MulAction (rationalPoints (baseChanged k K G)) D.ReducedBuilding := inferInstance
  have eq_of_val_eq {p q : D.Apartment} (heq : p.val = q.val) : p = q :=
    KPApartmentData.Apartment.ext heq
  set_option backward.isDefEq.respectTransparency true in
  with_reducible
    let apartmentAction := @KPApartmentData.galoisAction k K _ _ _ T G _ i m ω D hD σ
    let buildingAction := @KPApartmentData.galoisQuotientAction k K _ _ _ T G i m _ ω D hD σ
    have hmap := @KPApartmentData.galoisQuotientAction_apartmentMap k K _ _ _
      T G i m _ ω D hD σ
    have hsemi := @KPApartmentData.galoisQuotientAction_smul k K _ _ _ T G i m _ ω D hD σ
    have hval₀ := @KPApartmentData.galoisAction_val k K _ _ _ T G _ i m ω D hD σ x₀
    have hx₀' : apartmentAction x₀ = x₀ := eq_of_val_eq (hval₀.trans (hx₀ σ))
    have twisted (x : D.Apartment)
        (hx : buildingAction (h • D.apartmentMap x) = h • D.apartmentMap x) :
        n σ • apartmentAction x = x := by
      have hequiv := D.apartmentMap_smul (n σ) (apartmentAction x)
      have hn' := congrArg
        (fun a : rationalPoints (baseChanged k K G) => a • D.apartmentMap (apartmentAction x)) (hn σ)
      exact fixed_of_fixed_translate hinj (s := buildingAction) (h := h)
        (k := rationalConjugate k K G σ h) (x := x) (x' := n σ • apartmentAction x)
        (hequiv.trans hn') (hmap x) (hsemi h (D.apartmentMap x)) hx
    have ht₀ := twisted x₀ ((congrArg buildingAction hfix₀).trans
      ((hmap x₀).trans ((congrArg D.apartmentMap hx₀').trans hfix₀.symm)))
    have ht₁ := twisted x₁ ((congrArg buildingAction hx₁).trans ((hy σ).trans hx₁.symm))
    exact fixed_vsub_of_affine_fixed
      (V := TranslationSpace (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i))
      (s := apartmentAction) (t := (n σ • ·))
      (@KPApartmentData.galoisAction_vadd k K _ _ _ T G _ i m ω D hD σ)
      (KPApartmentData.smul_vadd (D := D) (n σ)) ht₀ ht₁

set_option maxHeartbeats 400000 in
/-- If `h` fixes the image of `(x₁ -ᵥ x₀) +ᵥ x₀ = x₁` and carries it to a coefficient-fixed
point `y` of the reduced building, then `x₁` is a coefficient-fixed apartment point with image
`y`, by injectivity of the apartment map. -/
private theorem exists_fixed_apartmentPoint_of_translate
    (hinj : Function.Injective D.apartmentMap)
    (h : rationalPoints (baseChanged k K G)) (x₀ x₁ : D.Apartment)
    (hfix₁ : h • D.apartmentMap ((x₁ -ᵥ x₀) +ᵥ x₀) = D.apartmentMap ((x₁ -ᵥ x₀) +ᵥ x₀))
    (y : D.ReducedBuilding)
    (hy : ∀ σ : K ≃ₐ[k] K, KPApartmentData.galoisQuotientAction k K i D hD σ y = y)
    (hx₁ : h • D.apartmentMap x₁ = y) :
    ∃ x : D.Apartment,
      (∀ σ : K ≃ₐ[k] K, RootFunctionFamily.galoisAction k K T G σ x.val = x.val) ∧
        D.apartmentMap x = y := by
  have hvadd : (x₁ -ᵥ x₀) +ᵥ x₀ = x₁ := vsub_vadd x₁ x₀
  rw [hvadd] at hfix₁
  have hxy : D.apartmentMap x₁ = y := hfix₁.symm.trans hx₁
  refine ⟨x₁, fun σ => ?_, hxy⟩
  have hmap := congrArg (KPApartmentData.galoisQuotientAction k K i D hD σ) hxy
  rw [KPApartmentData.galoisQuotientAction_apartmentMap, hy σ, ← hxy] at hmap
  have heq := hinj hmap
  exact (KPApartmentData.galoisAction_val k K i D hD σ x₁).symm.trans
    (congrArg (fun x : D.Apartment => x.val) heq)

end FixedTranslation

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
/-- Proof of `UnramifiedTorusUnitFixedApartmentReductionStatement`. -/
theorem unramifiedTorusUnitFixedApartmentReduction :
    UnramifiedTorusUnitFixedApartmentReductionStatement.{u} := by
  intro hP1 hP2 hP3 F _ _ _ _ G hG S iS hiS T iT f hf
  let hAffine : IsAffineHom G.X.hom := hG.isAffineHom
  intro hiT
  have := mono_of_isMaximalSplitTorus hiT
  have hMono : Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left :=
    mono_of_isMaximalSplitTorus hiT
  intro D C h6 hD y hy hyU
  have hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G) :=
    connectedReductiveFieldExtensionStatement F (inertiaFixedField F) G hG
  have hinj : Function.Injective D.apartmentMap := D.apartmentMap_injective hGK hiT
  have href := unramifiedGaloisFixedApartment.{u}
  unfold UnramifiedGaloisFixedApartmentStatement at href
  unfold UnramifiedFixedPointTransporterStatement at hP1
  unfold UnramifiedTwistedFixedTranslationStatement at hP2
  unfold UnramifiedSplitTranslationFixerStatement at hP3
  with_reducible
    have hpoint := href F G hG T iT hiT D hD
    obtain ⟨x₀, hx₀⟩ := hpoint
    have htransport := hP1 F G hG S iS hiS T iT f hf hiT D C h6 hD x₀ hx₀ y hy hyU
    obtain ⟨h, hcomm, hfix₀, hN, x₁, hx₁⟩ := htransport
    let n : (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →
        normalizerPoints
          (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
          ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT) :=
      fun σ => ⟨_, hN σ⟩
    have hn : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
        ((n σ : rationalPoints (baseChanged F (inertiaFixedField F) G))) =
          h⁻¹ * rationalConjugate F (inertiaFixedField F) G σ h := fun σ => rfl
    have hv := @fixed_vsub_of_coefficient_fixed_translates F (inertiaFixedField F) _ _ _
      T G hAffine iT hMono _ D hD hinj h n hn x₀ x₁ hx₀ hfix₀ y hy hx₁
    have hmem := hP2 F G hG S iS hiS T iT f hf hiT h hcomm n hn _ hv
    have hfix₁ := hP3 F G hG S iS hiS T iT f hf hiT D C h6 h hcomm x₀ hfix₀ _ hmem
    exact @exists_fixed_apartmentPoint_of_translate F (inertiaFixedField F) _ _ _
      T G hAffine iT hMono _ D hD hinj h x₀ x₁ hfix₁ y hy hx₁

end Langlands.Geometry.Building
