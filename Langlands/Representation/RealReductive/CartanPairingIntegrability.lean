import Langlands.Representation.RealReductive.CartanWeylPushforward
import Langlands.Representation.RealReductive.CartanExtensionIntegrable

/-! # Absolute integrability from Cartan orbital bounds -/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
  Set Topology
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The absolute orbital integral multiplied by the square root of the absolute discriminant. -/
def normalizedAbsoluteCartanOrbitalIntegral (R : RealReductiveGroup A G)
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (f : R.zeroGroup → ℂ) (s : R.cartanSubgroup 𝔥) : ℝ :=
  Real.sqrt |R.weylDiscriminant (s : G)| *
    ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup) f q‖ ∂ν

/-- An integrable Cartan majorant of the product of the normalized absolute orbital
integral and normalized character gives integrability on the regular Cartan conjugates. -/
theorem integrableOn_mul_of_cartanOrbitalMajorant (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hComp : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    {f Θ : R.zeroGroup → ℂ}
    (hMeas : AEStronglyMeasurable (fun g => f g * Θ g) μ)
    (hConj : ∀ (x : R.zeroGroup) {g : R.zeroGroup}, R.IsRegular (g : G) →
      Θ (x⁻¹ * g * x) = Θ g)
    (hOrbit : ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup) f) ν)
    {B : R.cartanSubgroup 𝔥 → ℝ} (hB : Integrable B μH)
    (hBound : ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
      (Real.sqrt |R.weylDiscriminant (s : G)| * ‖Θ (s : R.zeroGroup)‖) *
        R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν f s ≤ B s) :
    IntegrableOn (fun g => f g * Θ g) (R.cartanRegularConjugates 𝔥) μ := by
  let H := R.cartanSubgroup 𝔥
  let ψ := R.cartanConjOrbit hR h𝔥.1
  let F (g : R.zeroGroup) := f g * Θ g
  let D (s : H) := |R.weylDiscriminant (s : G)|
  let d (s : H) := Real.toNNReal (D s)
  let η := μH.withDensity (fun s => (d s : ℝ≥0∞))
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : SecondCountableTopology R.zeroGroup := by
    have := secondCountableTopology_subgroup R.zeroGroupToUnits.range
    exact R.zeroGroupUnitsEquiv.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let : ν.Regular := hComp.regular
  have : SFinite η := inferInstanceAs (SFinite (μH.withDensity (fun s => (d s : ℝ≥0∞))))
  have hψ : Measurable ψ := (R.continuous_cartanConjOrbit hR h𝔥.1).measurable
  have hD : Continuous D := by
    have hden := R.isExpLieAlgebra_zeroGroupUnits.continuous_weylDenominator
      (R.isAbelianLieSubgroup_cartanRange hR h𝔥.1)
    have hcont := hden.abs.comp (R.cartanRangeEquiv 𝔥).continuous
    change Continuous (fun s : H => |R.isExpLieAlgebra_zeroGroupUnits.weylDenominator
      (R.cartanLieSubmoduleInZeroGroup 𝔥) (R.cartanRangeEquiv 𝔥 s)|) at hcont
    simpa only [D, R.weylDenominator_cartanRangeEquiv hR h𝔥.1] using hcont
  have hd : Measurable d := hD.measurable.real_toNNReal
  have hmap : (ν.prod η).map ψ =
      (Nat.card (R.cartanWeylGroup 𝔥) : ℝ≥0∞) • μ.restrict (R.cartanRegularConjugates 𝔥) :=
    R.map_cartanConjOrbit_eq_smul hR h𝔥 μ μH ν hComp
  have hMeasMap : AEStronglyMeasurable F ((ν.prod η).map ψ) := by
    rw [hmap]
    exact hMeas.restrict.smul_measure (Nat.card (R.cartanWeylGroup 𝔥) : ℝ≥0∞)
  have hMeasProd : AEStronglyMeasurable (F ∘ ψ) (ν.prod η) :=
    hMeasMap.comp_aemeasurable hψ.aemeasurable
  have hOrb (s : H) (hs : R.IsRegular (s : G)) (q : LeftQuotient H) :
      (F ∘ ψ) (q, s) =
        centralizingOrbitFunction H (s : R.zeroGroup) f q * Θ (s : R.zeroGroup) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hc : H ≤ Subgroup.centralizer {(s : R.zeroGroup)} :=
      fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
        (R.commute_of_mem_cartanSubgroup hR h𝔥.1 hx s.property).eq
    change F (R.cartanConjOrbit hR h𝔥.1 (Quotient.mk _ x, s)) = _
    rw [R.cartanConjOrbit_mk hR h𝔥.1 x s]
    change f (x⁻¹ * (s : R.zeroGroup) * x) * Θ (x⁻¹ * (s : R.zeroGroup) * x) = _
    rw [hConj x hs, centralizingOrbitFunction_mk hc f x]
  let b (s : H) := ∫ q, ‖(F ∘ ψ) (q, s)‖ ∂ν
  have hb (s : H) (hs : R.IsRegular (s : G)) :
      b s = (∫ q, ‖centralizingOrbitFunction H (s : R.zeroGroup) f q‖ ∂ν) *
        ‖Θ (s : R.zeroGroup)‖ := by
    simp only [b, hOrb s hs, norm_mul, integral_mul_const]
  have hReg : ∀ᵐ s : H ∂μH, R.IsRegular (s : G) :=
    R.ae_isRegular_cartanSubgroup hR h𝔥.1 μH
  have hRegη : ∀ᵐ s : H ∂η, R.IsRegular (s : G) :=
    (withDensity_absolutelyContinuous μH (fun s => (d s : ℝ≥0∞))).ae_le hReg
  have hProd : Integrable (F ∘ ψ) (ν.prod η) := by
    apply (integrable_prod_iff' hMeasProd).mpr
    refine ⟨hRegη.mono (fun s hs => ?_), ?_⟩
    · exact ((hOrbit s hs).mul_const _).congr
        (Filter.Eventually.of_forall fun q => (hOrb s hs q).symm)
    · change Integrable b η
      apply (integrable_withDensity_iff_integrable_coe_smul hd).mpr
      have hbMeas : AEStronglyMeasurable b η :=
        hMeasProd.norm.prod_swap.integral_prod_right'
      have hDbMeas : AEStronglyMeasurable (fun s => (d s : ℝ) • b s) μH :=
        (aestronglyMeasurable_withDensity_iff hd).mp hbMeas
      refine hB.mono' hDbMeas (hReg.mono fun s hs => ?_)
      have hb₀ : 0 ≤ b s := integral_nonneg fun _ => norm_nonneg _
      rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg hb₀,
        show (d s : ℝ) = D s from Real.coe_toNNReal _ (abs_nonneg _), hb s hs]
      convert hBound s hs using 1
      unfold normalizedAbsoluteCartanOrbitalIntegral
      calc
        _ = (Real.sqrt (D s) * Real.sqrt (D s)) *
            ((∫ q, ‖centralizingOrbitFunction H (s : R.zeroGroup) f q‖ ∂ν) *
              ‖Θ (s : R.zeroGroup)‖) := by rw [Real.mul_self_sqrt (abs_nonneg _)]
        _ = _ := by
          dsimp only [D]
          ring
  have hPull := (integrable_map_measure hMeasMap hψ.aemeasurable).mpr hProd
  rw [hmap] at hPull
  let : Finite (R.cartanWeylGroup 𝔥) := R.finite_cartanWeylGroup_of_thetaStable
    (connectedRealPointsInnerType A G R hR) h𝔥
  exact (integrable_smul_measure (c := (Nat.card (R.cartanWeylGroup 𝔥) : ℝ≥0∞))
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by simp)).mp hPull

/-- Polynomial character growth and sufficiently rapid decay of the normalized
absolute orbital integral give integrability on the regular Cartan conjugates. -/
theorem integrableOn_mul_of_cartanOrbitalDecay (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hComp : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    {f Θ : R.zeroGroup → ℂ}
    (hMeas : AEStronglyMeasurable (fun g => f g * Θ g) μ)
    (hConj : ∀ (x : R.zeroGroup) {g : R.zeroGroup}, R.IsRegular (g : G) →
      Θ (x⁻¹ * g * x) = Θ g)
    (hOrbit : ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup) f) ν)
    {growth decay C K : ℝ} (hC : 0 ≤ C)
    (hGap : (Module.finrank ℝ (R.cartanSplitSubspace 𝔥) : ℝ) < decay - growth)
    (hGrowth : ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
      Real.sqrt |R.weylDiscriminant (s : G)| * ‖Θ (s : R.zeroGroup)‖ ≤
        C * (1 + R.cartanLength (s : G)) ^ growth)
    (hDecay : ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
      R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν f s ≤
        K * (1 + R.cartanLength (s : G)) ^ (-decay)) :
    IntegrableOn (fun g => f g * Θ g) (R.cartanRegularConjugates 𝔥) μ := by
  have hInt := (integrable_cartanLength_rpow hR h𝔥 μH hGap).const_mul (C * K)
  refine integrableOn_mul_of_cartanOrbitalMajorant hR h𝔥 μ μH ν hComp hMeas hConj hOrbit
    hInt (fun s hs => ?_)
  let a := 1 + R.cartanLength (s : G)
  have ha : 0 < a := by
    dsimp [a]
    linarith [R.cartanLength_nonneg (s : G)]
  have hOrbNonneg : 0 ≤ R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν f s :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hExponent : growth + -decay = -(decay - growth) := by ring
  calc
    _ ≤ (C * a ^ growth) * (K * a ^ (-decay)) :=
      mul_le_mul (hGrowth s hs) (hDecay s hs) hOrbNonneg
        (mul_nonneg hC (Real.rpow_nonneg ha.le _))
    _ = (C * K) * a ^ (-(decay - growth)) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add ha, hExponent]

end Langlands.RealReductive.RealReductiveGroup
