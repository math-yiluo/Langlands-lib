import Langlands.Geometry.Building.KPFiniteUnramifiedMoyPrasadIsomorphismStatement
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LiftDepth
import Langlands.Geometry.Building.UnramifiedDepth.Finite.TwistedGalois
import Langlands.Geometry.Building.UnramifiedDepth.Finite.CommonQuotient

/-! # The finite unramified Moy–Prasad square at matching lifted points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option quotPrecheck false

private theorem genericLieCoefficientAction_eq_galoisMap
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    (σ : inertiaFixedField k ≃ₐ[k] inertiaFixedField k) :
    Function.Semiconj id (genericLieCoefficientAction (R := fixedFieldIntegers k) H σ)
      (genericLieGaloisMap H σ) := by
  intro X
  simp only [id_eq]
  rw [genericLieGaloisMap_apply, genericLieCoefficientAction_apply]

private theorem unramifiedLift_identifiesDepthMembership
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    (P : ParahoricBuildingData H) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)
    {t : P.UnramifiedComparisonTorus} (A : t.ApartmentLift) :
    MoyPrasadHom.IdentifiesDepthMembership (rationalExtend k (inertiaFixedField k) H)
      (GenericLie.baseChangeMap ↥𝒪[k] (fixedFieldIntegers k) (inertiaFixedField k) H)
      (P.minimalCongruentMoyPrasad h x) (A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x))
      (fun v => (P.moyPrasadLie hG hP h x v).toAddSubgroup)
      (fun v => (A.buildingData.moyPrasadDepthLie A.centralizer_isTorus (A.e x) v).toAddSubgroup) := by
  refine ⟨P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x moyPrasadUnramifiedLiftTransport A, ?_⟩
  intro v X
  with_reducible_and_instances
    exact mem_toAddSubgroup_iff_of_mem_iff
      (P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x moyPrasadUnramifiedLiftTransport A v X)

section FiniteComparison

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  [finiteAlg : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [upperAlg : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlg.toSMul finiteAlg.toSMul]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Oₗ" => fixedFieldIntegers l
local notation "Oꜰ" => fixedFieldIntegers F
local notation "Gₗ" => baseChanged F l G
local notation "G_L" => baseChanged l Kₗ (baseChanged F l G)
local notation "G_K" => baseChanged F Kꜰ G

set_option allowUnsafeReducibility true in
attribute [local irreducible] GroupScheme.baseChange

set_option allowUnsafeReducibility true in
attribute [local irreducible] rationalExtend translatedUpperPointMap translatedUpperLieMap
  GenericLie.baseChangeMap GenericLie.map MoyPrasadHom.Commutes MoyPrasadHom.TowerTriangle

private local instance sourceAffine : IsAffineHom (Gₗ).X.hom :=
  DynamicBaseSmoothConnected.isAffineHom_baseChange (G := G) (baseMap F l)

private local instance upperSourceAffine : IsAffineHom (G_L).X.hom :=
  DynamicBaseSmoothConnected.isAffineHom_baseChange (G := Gₗ) (baseMap l Kₗ)

private local instance upperTargetAffine : IsAffineHom (G_K).X.hom :=
  DynamicBaseSmoothConnected.isAffineHom_baseChange (G := G) (baseMap F Kꜰ)

variable (P : ParahoricBuildingData G)
  (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms)
  (h₁ : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)

local notation "A" => P.unramifiedApartmentLift.2
local notation "Jꜰ" =>
  (A).buildingData.minimalCongruentMoyPrasad (A).centralizer_isTorus ((A).e x)
local notation "Vꜰ" => (A).buildingData.moyPrasadDepthLie (A).centralizer_isTorus ((A).e x)

private theorem mem_iff_of_mem_toAddSubgroup_iff
    {R S U W : Type u} [Ring R] [Ring S] [AddCommGroup U] [AddCommGroup W]
    [Module R U] [Module S W] {M : Submodule R U} {N : Submodule S W} {X : U} {Y : W}
    (h : X ∈ M.toAddSubgroup ↔ Y ∈ N.toAddSubgroup) : X ∈ M ↔ Y ∈ N :=
  h

set_option maxHeartbeats 550000 in
private theorem translated_maps_equivariant
    (q : rationalPoints Gₗ) (e : Kₗ ≃ₐ[l] Kꜰ)
    (he : ∀ z : Kₗ, algebraMap Kₗ Kꜰ z = e z) :
    let θ := translatedUpperPointMap F l Kₗ Kꜰ G q
    let j := (towerBaseChangeIso F l Kꜰ G).hom
    let δ := translatedUpperLieMap l Kₗ Kꜰ j Oₗ Oꜰ q
    (∀ σ : Kₗ ≃ₐ[l] Kₗ, Function.Semiconj θ (rationalConjugate l Kₗ Gₗ σ)
      (rationalConjugate F Kꜰ G ((e.autCongr σ).restrictScalars F))) ∧
    (∀ σ : Kₗ ≃ₐ[l] Kₗ, Function.Semiconj δ (genericLieCoefficientAction Gₗ σ)
      (genericLieCoefficientAction G ((e.autCongr σ).restrictScalars F))) := by
  intro θ j δ
  let τ (σ : Kₗ ≃ₐ[l] Kₗ) := e.autCongr σ
  have hτ (σ : Kₗ ≃ₐ[l] Kₗ) (z : Kₗ) : algebraMap Kₗ Kꜰ (σ z) = τ σ (algebraMap Kₗ Kꜰ z) := by
    rw [he (σ z), he z]
    change e (σ z) = (e.autCongr σ) (e z)
    rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · intro σ
    with_reducible_and_instances
      exact twistedUpperPointMap_conjugate F l Kₗ Kꜰ G q σ (τ σ) (hτ σ)
  · intro σ
    with_reducible_and_instances
      exact @upperLieMap_twisted_coefficientAction l Kₗ Kꜰ _ _ _ _ _ _ _
        Gₗ _ G_K _ j Oₗ Oꜰ _ _ q σ (τ σ) (genericLieCoefficientAction G ((τ σ).restrictScalars F))
        (hτ σ) (@map_towerBaseChangeIso_coefficientAction F l Kꜰ _ _ _ _ _ _ _ G _ Oꜰ _ _ (τ σ))

set_option maxHeartbeats 550000 in
private theorem equivariant_maps_at_finite_lift
    (q : rationalPoints Gₗ) (e : Kₗ ≃ₐ[l] Kꜰ)
    (he : ∀ z : Kₗ, algebraMap Kₗ Kꜰ z = e z)
    {J : Subgroup (rationalPoints G_K)} {R S : AddSubgroup (GenericLie Oꜰ G_K)}
    (φK : MoyPrasadHom J R S)
    (hGal : ∀ σ : Kꜰ ≃ₐ[F] Kꜰ, MoyPrasadHom.Commutes
      (rationalConjugate F Kꜰ G σ).toMonoidHom (genericLieGaloisMap (F := F) G σ) φK φK) :
    HasEquivariantUpperMaps (l := l) (G := Gₗ)
      (translatedUpperPointMap F l Kₗ Kꜰ G q)
      (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q) φK := by
  let τ (σ : Kₗ ≃ₐ[l] Kₗ) := e.autCongr σ
  let σPoint (σ : Kₗ ≃ₐ[l] Kₗ) := rationalConjugate F Kꜰ G ((τ σ).restrictScalars F)
  let σLie (σ : Kₗ ≃ₐ[l] Kₗ) := genericLieGaloisMap (F := F) G ((τ σ).restrictScalars F)
  let aLie (σ : Kₗ ≃ₐ[l] Kₗ) := genericLieCoefficientAction (R := Oₗ) Gₗ σ
  let bLie (σ : Kₗ ≃ₐ[l] Kₗ) := genericLieCoefficientAction (R := Oꜰ) G ((τ σ).restrictScalars F)
  obtain ⟨hPoint, hLie⟩ := translated_maps_equivariant (F := F) (l := l) (G := G) q e he
  refine ⟨σPoint, σLie, aLie, bLie, genericLieCoefficientAction_eq_galoisMap Gₗ,
    fun σ => genericLieCoefficientAction_eq_galoisMap G ((τ σ).restrictScalars F),
    hPoint, hLie, fun σ => hGal ((τ σ).restrictScalars F)⟩

set_option maxHeartbeats 550000 in
private theorem comparison_at_matching_points
    (Q : ParahoricBuildingData (baseChanged F l G))
    (hQ : Q.SatisfiesApartmentAxioms) (h₂ : Q.MinimalCongruentCentralizerOrder)
    (q : rationalPoints Gₗ) (y : Q.Apartment)
    (hMatch : UnramifiedLiftPointsMatch P Q x q y) {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h₁ x r s)
    (ψ : Q.BaseMoyPrasadHom hG hQ h₂ y r s)
    (hψs : Function.Surjective ψ)
    (hψk : ψ.ker = (Q.minimalCongruentMoyPrasad h₂ y s).subgroupOf (Q.minimalCongruentMoyPrasad h₂ y r))
    (hDepth : MoyPrasadHom.IdentifiesDepthMembership
      (finiteUnramifiedDepthPointMap (F := F) (l := l) (G := G) q)
      (finiteUnramifiedDepthLieMap (F := F) (l := l) (G := G) q)
      (P.minimalCongruentMoyPrasad h₁ x) (Q.minimalCongruentMoyPrasad h₂ y)
      (fun v => (P.moyPrasadLie hG hP h₁ x v).toAddSubgroup)
      (fun v => (Q.moyPrasadLie hG hQ h₂ y v).toAddSubgroup))
    (hSquare : MoyPrasadHom.Commutes
      (finiteUnramifiedDepthPointMap (F := F) (l := l) (G := G) q)
      (finiteUnramifiedDepthLieMap (F := F) (l := l) (G := G) q) φ ψ) :
    HasFiniteUnramifiedMoyPrasadComparisonWithTower (F := F) (l := l) (G := G)
      P Q hG hP hQ h₁ h₂ x r s φ := by
  obtain ⟨hPoints, hLie⟩ := hDepth
  refine ⟨q, y, hMatch, hPoints, ?_, ψ, hψs, hψk, hSquare⟩
  intro v X
  with_reducible_and_instances exact mem_iff_of_mem_toAddSubgroup_iff (hLie v X)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency true in
private theorem restriction_data_at_filtered_lifts
    (Q : ParahoricBuildingData (baseChanged F l G))
    (q : rationalPoints Gₗ) (y : Q.Apartment)
    {J : ℝ≥0 → Subgroup (rationalPoints G_K)} {V : ℝ≥0 → AddSubgroup (GenericLie Oꜰ G_K)}
    (hθ : Function.Bijective (translatedUpperPointMap F l Kₗ Kꜰ G q))
    (hδ : Function.Bijective
      (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q))
    (hTop :
      let B := Q.unramifiedApartmentLift.2
      MoyPrasadHom.IdentifiesDepthMembership (translatedUpperPointMap F l Kₗ Kꜰ G q)
        (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q)
        (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e y)) J
        (fun v => (B.buildingData.moyPrasadDepthLie B.centralizer_isTorus (B.e y) v).toAddSubgroup) V)
    (e : Kₗ ≃ₐ[l] Kꜰ) (he : ∀ t : Kₗ, algebraMap Kₗ Kꜰ t = e t)
    {r s : ℝ≥0}
    (φK : MoyPrasadHom (J r) (V r) (V s))
    (hsurj : Function.Surjective φK)
    (hker : φK.ker = (J s).subgroupOf (J r))
    (hGal : ∀ σ : Kꜰ ≃ₐ[F] Kꜰ, MoyPrasadHom.Commutes
      (rationalConjugate F Kꜰ G σ).toMonoidHom (genericLieGaloisMap (F := F) G σ) φK φK) :
    HasFiniteMoyPrasadRestrictionData (l := l) (G := Gₗ) Q y
      (J := J) (V := V) (translatedUpperPointMap F l Kₗ Kꜰ G q)
      (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q)
      (r := r) (s := s) φK := by
  have hEquiv := equivariant_maps_at_finite_lift (F := F) (l := l) (G := G) q e he φK hGal
  exact ⟨hθ, hδ, hTop, hsurj, hker, hEquiv⟩

set_option maxHeartbeats 550000 in
omit finiteAlg [IsScalarTower F l (inertiaFixedField F)] upperAlg upperTower in
private theorem restrict_at_filtered_lifts (hG : MoyPrasadModelStatement.{u})
    (Q : ParahoricBuildingData (baseChanged F l G))
    (hQ : Q.SatisfiesApartmentAxioms) (h₂ : Q.MinimalCongruentCentralizerOrder) (y : Q.Apartment)
    {J : ℝ≥0 → Subgroup (rationalPoints G_K)} {V : ℝ≥0 → AddSubgroup (GenericLie Oꜰ G_K)}
    (θ : rationalPoints G_L →* rationalPoints G_K) (δ : GenericLie Oₗ G_L →+ GenericLie Oꜰ G_K)
    {r s : ℝ≥0} (hrs : r ≤ s) (φK : MoyPrasadHom (J r) (V r) (V s))
    (hData : HasFiniteMoyPrasadRestrictionData (l := l) (G := Gₗ) Q y
      (J := J) (V := V) θ δ (r := r) (s := s) φK) :
    HasFiniteMoyPrasadRestriction (l := l) (G := Gₗ) Q hG hQ h₂ y θ δ (r := r) (s := s) φK :=
  @finiteMoyPrasadRestriction_of_data l _ _ _ _ Gₗ sourceAffine Q hG hQ h₂ y r s hrs
    (rationalPoints G_K) (GenericLie Oꜰ G_K) _ _ J V θ δ φK hData

private def FiniteSquareDataAtLift
    (Q : ParahoricBuildingData (baseChanged F l G))
    (hQ : Q.SatisfiesApartmentAxioms) (h₂ : Q.MinimalCongruentCentralizerOrder)
    (q : rationalPoints Gₗ) (y : Q.Apartment) {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h₁ x r s)
    (φK : (A).buildingData.UnramifiedMoyPrasadHom (A).centralizer_isTorus ((A).e x) r s) : Prop :=
  HasFiniteMoyPrasadSquareData (l := l) (G := Gₗ) Q hG hQ h₂ y
    (J₀ := P.minimalCongruentMoyPrasad h₁ x) (J := Jꜰ)
    (V₀ := fun v => (P.moyPrasadLie hG hP h₁ x v).toAddSubgroup) (V := fun v => (Vꜰ v).toAddSubgroup)
    (translatedUpperPointMap F l Kₗ Kꜰ G q)
    (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q)
    (rationalExtend F Kꜰ G) (GenericLie.baseChangeMap ↥𝒪[F] Oꜰ Kꜰ G) φ φK
    (rationalExtend F l G) (GenericLie.baseChangeMap ↥𝒪[F] ↥𝒪[l] l G)
    (MulAut.conj q⁻¹) (GenericLie.map ↥𝒪[l] ((Gₗ).innerIso q⁻¹).hom)
    (finiteUnramifiedDepthPointMap (F := F) (l := l) (G := G) q)
    (finiteUnramifiedDepthLieMap (F := F) (l := l) (G := G) q)

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency true in
private theorem square_data_at_lift
    (Q : ParahoricBuildingData (baseChanged F l G))
    (hQ : Q.SatisfiesApartmentAxioms) (h₂ : Q.MinimalCongruentCentralizerOrder)
    (q : rationalPoints Gₗ) (y : Q.Apartment) {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h₁ x r s)
    (φK : (A).buildingData.UnramifiedMoyPrasadHom (A).centralizer_isTorus ((A).e x) r s)
    (hTop :
      let B := Q.unramifiedApartmentLift.2
      MoyPrasadHom.IdentifiesDepthMembership (translatedUpperPointMap F l Kₗ Kꜰ G q)
        (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q)
        (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e y)) Jꜰ
        (fun v => (B.buildingData.moyPrasadDepthLie B.centralizer_isTorus (B.e y) v).toAddSubgroup)
        (fun v => (Vꜰ v).toAddSubgroup))
    (hRestriction : HasFiniteMoyPrasadRestriction (l := l) (G := Gₗ) Q hG hQ h₂ y
      (translatedUpperPointMap F l Kₗ Kꜰ G q)
      (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q)
      (r := r) (s := s) φK)
    (hBase : MoyPrasadHom.Commutes (rationalExtend F Kꜰ G)
      (GenericLie.baseChangeMap ↥𝒪[F] Oꜰ Kꜰ G) φ φK) :
    FiniteSquareDataAtLift (F := F) (l := l) (G := G) P hG hP h₁ x Q hQ h₂ q y φ φK := by
  unfold FiniteSquareDataAtLift HasFiniteMoyPrasadSquareData
  let B := Q.unramifiedApartmentLift.2
  let θ := translatedUpperPointMap F l Kₗ Kꜰ G q
  let j := (towerBaseChangeIso F l Kꜰ G).hom
  let δ := translatedUpperLieMap l Kₗ Kꜰ j Oₗ Oꜰ q
  have hL := (unramifiedLift_identifiesDepthMembership (k := l) (H := Gₗ) Q hG hQ h₂ y B).comp hTop
  have hF := unramifiedLift_identifiesDepthMembership (k := F) (H := G) P hG hP h₁ x (A)
  let f := rationalExtend F l G
  let d := GenericLie.baseChangeMap ↥𝒪[F] ↥𝒪[l] l G
  let t := MulAut.conj q⁻¹
  let z := GenericLie.map ↥𝒪[l] ((Gₗ).innerIso q⁻¹).hom
  let fLower := finiteUnramifiedDepthPointMap (F := F) (l := l) (G := G) q
  let dLower := finiteUnramifiedDepthLieMap (F := F) (l := l) (G := G) q
  have ht : t.toMonoidHom.comp f = fLower := rfl
  have hz : z.toAddMonoidHom.comp d = dLower := rfl
  have hp := twistedUpperPointMap_extend F l Kₗ Kꜰ G q
  have hl := twistedUpperLieMap_extend F l Kₗ Kꜰ G ↥𝒪[F] ↥𝒪[l] Oₗ Oꜰ q
  refine ⟨?_, ht, hz, ?_, ?_, ?_, ?_, ?_⟩
  · with_reducible_and_instances exact hRestriction
  · with_reducible_and_instances exact hF
  · with_reducible_and_instances exact hL
  · with_reducible_and_instances exact hp
  · with_reducible_and_instances exact hl
  · with_reducible_and_instances exact hBase

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency true in
private theorem compare_at_filtered_lifts
    (Q : ParahoricBuildingData (baseChanged F l G))
    (hQ : Q.SatisfiesApartmentAxioms) (h₂ : Q.MinimalCongruentCentralizerOrder)
    (q : rationalPoints Gₗ) (y : Q.Apartment)
    (hDepth : IdentifiesLiftDepths (F := F) (l := l) (G := G) (H := Gₗ)
      (P := P) (Q := Q) (A) Q.unramifiedApartmentLift.2 x y
      (translatedUpperPointMap F l Kₗ Kꜰ G q)
      (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom Oₗ Oꜰ q))
    (e : Kₗ ≃ₐ[l] Kꜰ) (he : ∀ t : Kₗ, algebraMap Kₗ Kꜰ t = e t)
    {r s : ℝ≥0} (hrs : r ≤ s)
    (φ : P.BaseMoyPrasadHom hG hP h₁ x r s)
    (φK : (A).buildingData.UnramifiedMoyPrasadHom (A).centralizer_isTorus ((A).e x) r s)
    (hsurj : Function.Surjective φK)
    (hker : φK.ker = (Jꜰ s).subgroupOf (Jꜰ r))
    (hGal : ∀ σ : Kꜰ ≃ₐ[F] Kꜰ, MoyPrasadHom.Commutes
      (rationalConjugate F Kꜰ G σ).toMonoidHom (genericLieGaloisMap (F := F) G σ) φK φK)
    (hBase : MoyPrasadHom.Commutes (rationalExtend F Kꜰ G)
      (GenericLie.baseChangeMap ↥𝒪[F] Oꜰ Kꜰ G) φ φK) :
    HasFiniteMoyPrasadComparisonAt (l := l) (G := Gₗ) Q hG hQ h₂ y
      (P.minimalCongruentMoyPrasad h₁ x) (fun v => (P.moyPrasadLie hG hP h₁ x v).toAddSubgroup) φ
      (finiteUnramifiedDepthPointMap (F := F) (l := l) (G := G) q)
      (finiteUnramifiedDepthLieMap (F := F) (l := l) (G := G) q) := by
  let θ := translatedUpperPointMap F l Kₗ Kꜰ G q
  let j := (towerBaseChangeIso F l Kꜰ G).hom
  let δ := translatedUpperLieMap l Kₗ Kꜰ j Oₗ Oꜰ q
  obtain ⟨hθ, hδ, hFiltration⟩ := hDepth
  have hTop := MoyPrasadHom.IdentifiesDepthMembership.of_map_eq hθ.injective hFiltration
  have hData := restriction_data_at_filtered_lifts (F := F) (l := l) (G := G) Q q y
    (J := Jꜰ) (V := fun v => (Vꜰ v).toAddSubgroup) hθ hδ hTop e he (r := r) (s := s) φK hsurj hker hGal
  have hRestriction := restrict_at_filtered_lifts (F := F) (l := l) (G := G) hG Q hQ h₂ y
    (J := Jꜰ) (V := fun v => (Vꜰ v).toAddSubgroup) θ δ hrs φK hData
  have hSquare := square_data_at_lift (F := F) (l := l) (G := G) P hG hP h₁ x
    Q hQ h₂ q y φ φK hTop hRestriction hBase
  unfold FiniteSquareDataAtLift at hSquare
  exact finiteMoyPrasadComparison_of_square_data (l := l) (G := Gₗ) Q hG hQ h₂ y hSquare

variable [FiniteDimensional F l] [Algebra l (SeparableClosure F)]
  [IsScalarTower F l (SeparableClosure F)] [IsScalarTower l (inertiaFixedField F) (SeparableClosure F)]

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency true in
/-- Descending the comparison over the common upper field at the matching
points gives a commuting square over the finite unramified extension. -/
theorem finiteUnramifiedComparison_of_upper
    (Q : ParahoricBuildingData (baseChanged F l G))
    (hQ : Q.SatisfiesApartmentAxioms) (h₂ : Q.MinimalCongruentCentralizerOrder)
    {r s : ℝ≥0} (hrs : r ≤ s)
    (hIndex : IsRamificationIndex F l 1)
    (he : ∀ t : Kₗ, algebraMap Kₗ Kꜰ t = hIndex.inertiaFixedFieldEquiv t)
    (φ : P.BaseMoyPrasadHom hG hP h₁ x r s)
    (φK : (A).buildingData.UnramifiedMoyPrasadHom (A).centralizer_isTorus ((A).e x) r s)
    (hsurj : Function.Surjective φK)
    (hker : φK.ker = (Jꜰ s).subgroupOf (Jꜰ r))
    (hGal : ∀ σ : Kꜰ ≃ₐ[F] Kꜰ, MoyPrasadHom.Commutes
      (rationalConjugate F Kꜰ G σ).toMonoidHom (genericLieGaloisMap (F := F) G σ) φK φK)
    (hBase : MoyPrasadHom.Commutes (rationalExtend F Kꜰ G)
      (GenericLie.baseChangeMap ↥𝒪[F] Oꜰ Kꜰ G) φ φK) :
    HasFiniteUnramifiedMoyPrasadComparisonWithTower (F := F) (l := l) (G := G)
      P Q hG hP hQ h₁ h₂ x r s φ := by
  let B := Q.unramifiedApartmentLift.2
  have hGeometry := exists_depthComparison_of_finiteUnramified (F := F) (l := l)
    (G := G) (P := P) (Q := Q) (t := P.unramifiedApartmentLift.1) (s := Q.unramifiedApartmentLift.1)
    (A) B hIndex he x
  obtain ⟨q, y, hMatch, hDepth⟩ := hGeometry
  have hMatching : UnramifiedLiftPointsMatch (F := F) (l := l) (G := G) P Q x q y := by
    unfold UnramifiedLiftPointsMatch
    with_reducible_and_instances exact hMatch
  obtain ⟨hDepth', ψ, hψs, hψk, hSquare⟩ :=
    compare_at_filtered_lifts (F := F) (l := l) (G := G) P hG hP h₁ x Q hQ h₂ q y
      hDepth hIndex.inertiaFixedFieldEquiv he hrs φ φK hsurj hker hGal hBase
  exact comparison_at_matching_points (F := F) (l := l) (G := G) P hG hP h₁ x
    Q hQ h₂ q y hMatching φ ψ hψs hψk hDepth' hSquare

end FiniteComparison

end Langlands.Geometry.Building
