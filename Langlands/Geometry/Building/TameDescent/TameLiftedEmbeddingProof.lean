import Langlands.Geometry.Building.TameDescent.LiftedCompatibility

/-! # Identifying the two lifts of a local building point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building
namespace LiftComparison

open DatumTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000

set_option maxHeartbeats 220000 in
private theorem full_unique :
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      ∀ e : ℕ,
      let L : Type u := inertiaFixedField l
      ∀ [Algebra F L] [IsScalarTower F l L],
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      ∀ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
        𝔅.IsTameDescentEmbedding F l G hG e ρ emb →
      let P := (𝔅.datum F G hG).base
      let Q := (𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)).base
      ∀ (t' : Q.UnramifiedComparisonTorus) (B : t'.ApartmentLift),
      UniqueDescent F L G (towerBaseChangeIso F l L G) B.buildingData P (B.buildingMap ∘ emb) := by
  intro 𝔅 h𝔅 F _ _ _ _ l _ _ _ _ _ _ _ e L _ _ G _ hG ρ hρ emb he P Q t' B
  have hQ := (h𝔅 l (baseChanged F l G) Q.isConnectedReductive).groupAxioms
  have hP := (h𝔅 F G hG).groupAxioms
  have ha : MapsCharts P.apartment Q.apartment emb := by
    intro g
    obtain ⟨q, _, a, _, h, _⟩ := he.apartments g
    exact ⟨q, a, h⟩
  have hcP : P.apartment.HasCommonApartments := hP.building.hasCommonApartments _
  have hcQ : Q.apartment.HasCommonApartments := hQ.building.hasCommonApartments _
  exact upper_compare F l G B P hcP hcQ ρ hρ emb
    he.injective he.equivariant he.range_eq ha

section Abstract

variable (F L : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [Algebra F L]
  [Algebra (inertiaFixedField F) L] [IsScalarTower F (inertiaFixedField F) L]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
  (f : H ≅ baseChanged F L G)
  {w : Valuation L (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData w H)

local notation "K" => inertiaFixedField F

private def FullAction (U : (L ≃ₐ[F] L) →* Equiv.Perm B.ReducedBuilding) : Prop :=
  ∀ σ, ∃ (c : rationalPoints H) (a : B.Apartment ≃ᵃ[ℝ] B.Apartment),
    B.apartment.IsChartIso B.apartment (act F L G f σ).toMonoidHom c a (U σ)

set_option maxHeartbeats 380000 in
private theorem lower_result
    {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (A : t.ApartmentLift)
    (m : P.ReducedBuilding → B.ReducedBuilding) (hu : UniqueDescent F L G f B P m)
    (hw : ∃ t : Lˣ, IntegerValuation.order w t = 1)
    (U : (L ≃ₐ[F] L) →* Equiv.Perm B.ReducedBuilding) (hU : FullAction F L G f B U)
    (I : A.buildingData.ReducedBuilding → B.ReducedBuilding) (hi : Function.Injective I)
    (he' : ∀ g y, I (g • y) = rationalPoints.map (f ≪≫ (towerBaseChangeIso F K L G).symm).inv
      (rationalExtend K L (baseChanged F K G) g) • I y)
    (hr : Set.range I = {y | ∀ τ : L ≃ₐ[K] L, U (τ.restrictScalars F) y = y})
    (ha : MapsCharts A.buildingData.apartment B.apartment I) :
    ∀ y, I (A.buildingMap y) = m y := by
  have he (g : rationalPoints (baseChanged F K G)) (y : A.buildingData.ReducedBuilding) :
      I (g • y) = rationalPoints.map f.inv (relativeRationalExtend F K L G g) • I y := by
    rw [he', Iso.trans_inv, Iso.symm_inv, rationalPoints.map_comp_apply,
      towerBaseChangeIso_map_extend]
  exact hu U hU (I ∘ A.buildingMap) (lower_smul F L G f B A I he)
    (lower_fixed F L G f B U A hw hU I hi he hr ha) (ha.comp (mapsCharts_lift A))

end Abstract

section Final

variable (F l : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l

variable [Algebra F (inertiaFixedField l)] [IsScalarTower F l (inertiaFixedField l)]
  [Algebra (inertiaFixedField F) (inertiaFixedField l)]
  [IsScalarTower F (inertiaFixedField F) (inertiaFixedField l)]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (A : t.ApartmentLift)
  {Q : ParahoricBuildingData (baseChanged F l G)} {t' : Q.UnramifiedComparisonTorus}
  (B : t'.ApartmentLift)

set_option maxHeartbeats 450000 in
private theorem restricted_action :
      let f := towerBaseChangeIso F l L G ≪≫ (towerBaseChangeIso F K L G).symm
      (∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (MaximalUnramified.valuation l)
          (Units.map σ.toMonoidHom x) = IntegerValuation.order (MaximalUnramified.valuation l) x) ∧
      ∃ U : (L ≃ₐ[F] L) →* Equiv.Perm B.buildingData.ReducedBuilding,
        FullAction F L G (towerBaseChangeIso F l L G) B.buildingData U ∧
        let τ := U.comp (AlgEquiv.restrictScalarsHom F : (L ≃ₐ[K] L) →* (L ≃ₐ[F] L))
        (∀ σ : L ≃ₐ[K] L, ∃ (t : rationalPoints (baseChanged l L (baseChanged F l G)))
          (a : B.buildingData.Apartment ≃ᵃ[ℝ] B.buildingData.Apartment),
          B.buildingData.apartment.IsChartIso B.buildingData.apartment
            ((rationalPoints.map f.inv).comp
              ((rationalConjugate K L (baseChanged F K G) σ).toMonoidHom.comp
                (rationalPoints.map f.hom))) t a (τ σ)) := by
  let f := towerBaseChangeIso F l L G
  have hw := MaximalUnramified.exists_order_eq_one l
  obtain ⟨U, hU⟩ := exists_action F L G f B.buildingData hw
    (fun σ => order_invariant l σ.toRingEquiv)
  refine ⟨fun σ => order_invariant l σ.toRingEquiv, U, hU, ?_⟩
  intro τ σ
  rw [← act_over F K L G (towerBaseChangeIso F l L G) σ]
  exact hU _

set_option maxHeartbeats 450000 in
private theorem descend (m : P.ReducedBuilding → B.buildingData.ReducedBuilding)
    (hu : UniqueDescent F L G (towerBaseChangeIso F l L G) B.buildingData P m) :
      let f := towerBaseChangeIso F l L G ≪≫ (towerBaseChangeIso F K L G).symm
      (∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (MaximalUnramified.valuation l)
          (Units.map σ.toMonoidHom x) = IntegerValuation.order (MaximalUnramified.valuation l) x) ∧
      ∃ τ : (L ≃ₐ[K] L) →* Equiv.Perm B.buildingData.ReducedBuilding,
        (∀ σ : L ≃ₐ[K] L, ∃ (t : rationalPoints (baseChanged l L (baseChanged F l G)))
          (a : B.buildingData.Apartment ≃ᵃ[ℝ] B.buildingData.Apartment),
          B.buildingData.apartment.IsChartIso B.buildingData.apartment
            ((rationalPoints.map f.inv).comp
              ((rationalConjugate K L (baseChanged F K G) σ).toMonoidHom.comp
                (rationalPoints.map f.hom))) t a (τ σ)) ∧
        ∀ I : A.buildingData.ReducedBuilding → B.buildingData.ReducedBuilding,
          Function.Injective I →
          (∀ (g : rationalPoints (baseChanged F K G)) y, I (g • y) =
            rationalPoints.map f.inv (rationalExtend K L (baseChanged F K G) g) • I y) →
          Set.range I = {y | ∀ σ, τ σ y = y} →
          (∀ g : rationalPoints (baseChanged F K G),
            ∃ (h : rationalPoints (baseChanged l L (baseChanged F l G)))
              (a : A.buildingData.Apartment →ᵃ[ℝ] B.buildingData.Apartment),
              ∀ x, I (g • A.buildingData.apartmentMap x) = h • B.buildingData.apartmentMap (a x)) →
          ∀ y, I (A.buildingMap y) = m y := by
  obtain ⟨ho, U, hU, hτ⟩ := restricted_action F l G B
  let τ := U.comp (AlgEquiv.restrictScalarsHom F : (L ≃ₐ[K] L) →* (L ≃ₐ[F] L))
  refine ⟨ho, τ, hτ, ?_⟩
  intro I hi hi' hr ha
  exact lower_result F L G (towerBaseChangeIso F l L G) B.buildingData A m hu
    (MaximalUnramified.exists_order_eq_one l) U hU I hi hi' hr ha

end Final

end LiftComparison

private theorem atIso {X : Sort*} (p q : X → Prop) (e : p = q)
    (x y : X) (e' : x = y) (hp : p x) : q y :=
  e ▸ e' ▸ hp

open Lean Meta Elab Tactic in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 460000 in
/-- The tame embedding agrees on local points with every upper fixed-point comparison. -/
theorem tameLiftedEmbedding : TameLiftedEmbeddingStatement.{u} := by
  intro 𝔅 h𝔅 F s₁ s₂ s₃ s₄ l t₁ t₂ t₃ t₄ al _ _ e K L a b c d G h hG ρ hρ emb he P Q t A t' B
  have hu := LiftComparison.full_unique 𝔅 h𝔅 F l e G hG ρ hρ emb he t' B
  have hz := @LiftComparison.descend F l s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ al a b c d G h
    P t A Q t' B (fun y => B.buildingMap (emb y)) hu
  run_tac withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let h ← instantiateMVars (← getLocalDeclFromUserName `hz).type
    let .letE _ hx hv hb _ := h.consumeMData | throwError "expected source isomorphism"
    let .letE _ tx tv tb _ := target.consumeMData | throwError "expected target isomorphism"
    let p := mkLambda `f .default hx hb
    let q := mkLambda `f .default tx tb
    let u ← getLevel hx
    let pr := mkApp8 (mkConst ``atIso [u]) hx p q (← mkEqRefl p) hv tv (← mkEqRefl hv)
      (← getLocalDeclFromUserName `hz).toExpr
    (← getMainGoal).assign pr

end Langlands.Geometry.Building
