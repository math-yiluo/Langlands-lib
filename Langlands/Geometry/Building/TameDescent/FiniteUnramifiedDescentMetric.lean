import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedGaloisAction
import Langlands.Geometry.Building.TameDescent.FixedLocusMetric

/-! # Metric comparison in finite unramified descent -/

set_option autoImplicit false
set_option maxHeartbeats 650000

noncomputable section

universe u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.KPBuildingDatum.UpperBuildingComparison

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [IsGalois F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [finiteAlgebra : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul]

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l
local notation "res" => (AlgEquiv.restrictNormalHom l :
  (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →* (l ≃ₐ[F] l))

variable {𝔅 : KPBuildingAssignment.{u}} {hG : IsConnectedReductive G}
  {P : (𝔅.datum F G hG).UnramifiedFixedBuildingData}
  {Q : (𝔅.datum l (baseChanged F l G)
    (isConnectedReductive_baseChanged F l G hG)).UnramifiedFixedBuildingData}
  (C : UpperBuildingComparison P Q)

/-- The upper metric restricts to a finite-action invariant realization. Every
invariant realization on the finite-field building induces one on the base. -/
theorem metric_comparison (h𝔅 : 𝔅.IsValid) (e : L ≃ₐ[l] K)
    (he : ∀ x : L, algebraMap L K x = e x)
    {ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)}
    (hagree : ∀ σ : K ≃ₐ[F] K, ∀ y,
      C.equiv (Q.emb (ρ (res σ) y)) = P.coeff.action σ (C.equiv (Q.emb y)))
    {b : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG}
    (hinj : Function.Injective b)
    (heq : ∀ (g : rationalPoints G) x, b (g • x) = rationalExtend F l G g • b x)
    (hrange : Set.range b = {y | ∀ s : l ≃ₐ[F] l, ρ s y = y}) :
    𝔅.HasTameMetricComparison F l G hG ρ b := by
  let B := 𝔅.buildingData F G hG
  let B' := 𝔅.baseChangeBuildingData F l G hG
  let lift : B'.ReducedBuilding → P.upper.ReducedBuilding := C.equiv ∘ Q.emb
  have hB := (h𝔅 F G hG).boundedSubgroups
  have hB' := (h𝔅 l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)).boundedSubgroups
  constructor
  · let := P.metric.metric
    let := P.metric.complete
    let := P.metric.isometric
    obtain ⟨R, hR⟩ := B'.exists_metricRealization_pullback_of_fixed hB'
      P.metric.nonpositivelyCurved (relativeRationalExtend F l K G)
      (fun τ : K ≃ₐ[l] K => P.coeff.action (τ.restrictScalars F))
      (fun τ => P.metric.coefficient_isometry (τ.restrictScalars F))
      lift (C.equiv.injective.comp Q.injective) C.equiv_emb_smul (C.range_equiv_emb e he)
    refine ⟨R, ?_⟩
    intro s
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K s
    let := R.metric
    apply Isometry.of_dist_eq
    intro x y
    have hs (z : B'.ReducedBuilding) : lift (ρ (res σ) z) = P.coeff.action σ (lift z) :=
      hagree σ z
    rw [hR, hs, hs, (P.metric.coefficient_isometry σ).dist_eq, ← hR]
  · intro R hR
    let := R.metric
    let := R.complete
    let := R.isometric
    exact B.exists_metricRealization_pullback_of_fixed hB R.nonpositivelyCurved
      (rationalExtend F l G) (fun s y => ρ s y) hR b hinj heq hrange

end Langlands.Geometry.Building.KPBuildingDatum.UpperBuildingComparison
