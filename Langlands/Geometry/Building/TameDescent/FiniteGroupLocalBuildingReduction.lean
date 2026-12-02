import Langlands.Geometry.Building.TameDescent.FixedPointApartmentGalois
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeCentralizerReductive

/-! # Reduction of the local-field fixed-point theorem to apartment descent -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- The apartment comparison over a local field descends from the apartment comparison
of a lift to the maximal unramified extension. The two unramified comparisons are for
that same lift, and the target model comparison uses the target building embedding. -/
def FixedPointApartmentDescentStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k]
      (G H : GroupScheme (Spec (CommRingCat.of k)))
      [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
      (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
      (φ : G ⟶ H), Mono φ.hom.hom.left →
    ∀ (BG : MaximalUnramified.BuildingData k (baseChanged k (inertiaFixedField k) G))
      (BH : MaximalUnramified.BuildingData k (baseChanged k (inertiaFixedField k) H))
      (ΓG : MaximalUnramified.SemilinearApartmentData (G := G) BG)
      (ΓH : MaximalUnramified.SemilinearApartmentData (G := H) BH)
      (eG : 𝔅.building k G hG → BG.ReducedBuilding)
      (eH : 𝔅.building k H hH → BH.ReducedBuilding),
      Function.Injective eH →
      (∀ g x, eH (g • x) = rationalExtend k (inertiaFixedField k) H g • eH x) →
      Set.range eH = {y | ∀ σ, ΓH.action σ y = y} →
      (𝔅.datum k G hG).HasUnramifiedApartmentComparison BG ΓG eG →
      (𝔅.datum k H hH).HasUnramifiedApartmentComparison BH ΓH eH →
      ∀ (EH : UnramifiedZeroDatum k (baseChanged k (inertiaFixedField k) H)),
        (𝔅.datum k H hH).HasUnramifiedModelComparison BH eH EH →
      ∀ (embK : BG.ReducedBuilding → BH.ReducedBuilding),
        MaximalUnramified.HasFixedPointApartmentComparison BG BH
          ((GroupScheme.baseChange (baseMap k (inertiaFixedField k))).map φ) embK →
      ∀ (emb : 𝔅.building k G hG → 𝔅.building k H hH),
        (∀ x, eH (emb x) = embK (eG x)) →
        (∀ (g : rationalPoints G) x, emb (g • x) = rationalPoints.map φ g • emb x) →
        𝔅.HasFixedPointApartmentComparison k hG hH φ emb

/-- The fixed-point theorem over the maximal unramified extension, extension of the
finite group action, and descent of the apartment formula imply the local-field theorem. -/
def FiniteGroupLocalBuildingReductionStatement : Prop :=
  FiniteGroupBuildingStatement.{u} → ThetaUnramifiedDescentStatement.{u} →
    FixedPointApartmentDescentStatement.{u} → FiniteGroupLocalBuildingStatement.{u}

set_option maxHeartbeats 1800000 in
private theorem exists_coefficientDescent
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {D : KPBuildingDatum G} (hUR : D.SatisfiesUnramifiedDescent) :
    let K := inertiaFixedField k
    let GK := baseChanged k K G
    ∃ (B : MaximalUnramified.BuildingData k GK)
      (Γ : MaximalUnramified.SemilinearApartmentData (G := G) B)
      (e : D.base.ReducedBuilding → B.ReducedBuilding),
      Function.Injective e ∧
      (∀ (g : rationalPoints G) x, e (g • x) = rationalExtend k K G g • e x) ∧
      Set.range e = {y | ∀ σ, Γ.action σ y = y} ∧
      D.HasUnramifiedApartmentComparison B Γ e ∧
      (∀ σ : K ≃ₐ[k] K, ∃ a : B.Apartment ≃ᵃ[ℝ] B.Apartment,
        (∀ x, Γ.apartment σ x = a x) ∧
        KPApartmentData.IsChartIso B.apartment B.apartment
          (rationalConjugate k K G σ).toMonoidHom 1 a (Γ.action σ)) ∧
      ∃ E : UnramifiedZeroDatum k GK, D.HasUnramifiedModelComparison B e E := by
  obtain ⟨T, i, f, hs, hGK, A, Z, h6, hA, hData⟩ := hUR
  let hi := hs.2.2.2
  let := mono_of_isMaximalSplitTorus hi
  let B := UnramifiedBuildingDescent.buildingData i hGK hi A Z h6
  let Γ := UnramifiedBuildingDescent.semilinearData i hGK hi Z h6 hA
  refine ⟨B, Γ, ?_⟩
  obtain ⟨e, he, hEq, hRange, hApart, hModel⟩ := hData
  refine ⟨e, he, hEq, hRange, hApart, ?_, hModel⟩
  intro σ
  exact ⟨KPApartmentData.galoisAffineAction k (inertiaFixedField k) i A hA σ, fun _ => rfl,
    UnramifiedBuildingDescent.isChartIso_semilinearData i hGK hi Z h6 hA σ⟩

set_option maxHeartbeats 1500000 in
/-- Restrict the upper fixed-point map to the coefficient-fixed loci, using apartment
rigidity to prove coefficient equivariance. -/
theorem finiteGroupLocalBuildingReduction : FiniteGroupLocalBuildingReductionStatement.{u} := by
  intro hUpper hTheta hApartments 𝔅 hValid hUR k _ _ _ _ H _ hH Θ _ _ hΘ θ C c hc G _ j hj hG hz ρ hρ
  let K := inertiaFixedField k
  let B := GroupScheme.baseChange (baseMap k K)
  let φ := j ≫ c
  obtain ⟨BG, ΓG, eG, heG, hEqG, hRangeG, hApartG, hGalG, -⟩ :=
    exists_coefficientDescent (hUR k G hG)
  obtain ⟨BH, ΓH, eH, heH, hEqH, hRangeH, hApartH, hGalH, EH, hModelH⟩ :=
    exists_coefficientDescent (hUR k H hH)
  obtain ⟨ρK, hρK, hComm, hRho⟩ :=
    hTheta 𝔅 hValid k H hH Θ θ ρ hρ BH ΓH
      (fun σ => by obtain ⟨a, -, ha⟩ := hGalH σ; exact ⟨1, a, ha⟩)
      eH heH hEqH hRangeH hApartH
  have hComp : B.map j ≫ B.map c = B.map φ := (B.map_comp j c).symm
  obtain ⟨embK, hEmbK, _, _⟩ := hUpper k (baseChanged k K H) BH.isConnectedReductive Θ hΘ
    ((B.mapAut H).comp θ) (B.obj C) (B.map c) (hc.baseChange (baseMap k K))
    (baseChanged k K G) (B.map j) (isOpenImmersion_baseChange_map (baseMap k K) j)
    BG.isConnectedReductive
    (hComp.symm ▸ hz) BH BG ρK hρK
  rw [hComp] at hEmbK
  have hGal := MaximalUnramified.fixedPointEmbedding_galoisEquivariant ΓG ΓH
    (fun σ => by obtain ⟨a, ha, -⟩ := hGalG σ; exact ⟨a, ha⟩)
    (fun σ => by obtain ⟨a, ha, -⟩ := hGalH σ; exact ⟨a, ha⟩)
    φ ρK hComm embK hEmbK
  obtain ⟨emb, hLift, hInj, hRange⟩ := exists_fixedLocusLift eG eH
    (fun σ x => ΓG.action σ x) (fun σ x => ΓH.action σ x)
    (fun t x => ρ t x) (fun t x => ρK t x) embK
    heG heH hRangeG hRangeH hEmbK.injective hEmbK.range_eq hGal hRho
  have hEq (g : rationalPoints G) (x : 𝔅.building k G hG) :
      emb (g • x) = rationalPoints.map φ g • emb x := by
    apply heH
    rw [hLift, hEqG, hEmbK.equivariant, hEqH, hLift, rationalExtend_map]
  have hMonoC : Mono c.hom.hom := hc.1
  have hMonoC' : Mono c.hom.hom.left := Over.mono_left_of_mono c.hom.hom
  have hMono : Mono φ.hom.hom.left := by
    change Mono (j.hom.hom.left ≫ c.hom.hom.left)
    infer_instance
  exact ⟨emb, hInj, hEq, hRange,
    hApartments 𝔅 hValid k G H hG hH φ hMono BG BH ΓG ΓH eG eH heH hEqH
      hRangeH hApartG hApartH EH hModelH embK hEmbK.apartments emb hLift hEq⟩

end Langlands.Geometry.Building
