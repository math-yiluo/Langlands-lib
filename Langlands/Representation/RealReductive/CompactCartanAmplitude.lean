import Langlands.Representation.RealReductive.CompactCartanOrbitalSmoothExtensionStatement
import Langlands.Representation.RealReductive.ConnectedWeylMeasures
import Langlands.Representation.RealReductive.CuspidalWeylProducts
import Langlands.Representation.RealReductive.QuadraticWeylFormula
import Langlands.Representation.RealReductive.CartanWeylFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The compact Cartan amplitude in the localized formula -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.QuotientIntegration CuspidalWeyl
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {L : List (𝔱 →ₗ[ℝ] ℂ)}

/-- The linear root product in compact Cartan coordinates. -/
def compactPhaseProduct (L : List (𝔱 →ₗ[ℝ] ℂ)) (X : 𝔱) : ℂ :=
  (L.map fun α => ((α X).im : ℂ)).prod

theorem continuous_compactPhaseProduct (L : List (𝔱 →ₗ[ℝ] ℂ)) :
    Continuous (compactPhaseProduct L) := by
  induction L with
  | nil => exact continuous_const
  | cons α L ih =>
    exact (Complex.continuous_ofReal.comp (Complex.continuous_im.comp α.continuous_of_finiteDimensional)).mul ih

/-- Near zero, singular exponentials lie on the linear root hyperplanes. -/
theorem eventually_compactPhaseProduct_eq_zero (ht : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hm : ∀ α, α ∈ L ↔ α ∈ Δ) :
    ∀ᶠ X : 𝔱 in 𝓝 0, ¬R.IsRegular (R.exp X) → compactPhaseProduct L X = 0 := by
  obtain ⟨P,hP,rfl⟩ := finite_system ht hΔ
  have hs : ∀ᶠ X : 𝔱 in 𝓝 0, ∀ α ∈ (P : Set (𝔱 →ₗ[ℝ] ℂ)),
      -Real.pi < (α X).im ∧ (α X).im < Real.pi := by
    rw [eventually_all_finite P.finite_toSet]
    intro α _
    have hc := (Complex.continuous_im.comp α.continuous_of_finiteDimensional)
    exact (isOpen_lt continuous_const hc |>.inter (isOpen_lt hc continuous_const)).mem_nhds
      (by simp [Real.pi_pos])
  filter_upwards [hs] with X hX hn
  have hx : R.exp X ∈ R.compactCartanSubgroup 𝔱 := by
    refine R.mem_compactCartanSubgroup.mpr ⟨R.exp_mem_connectedComponentOfOne X, ?_⟩
    intro Y hY
    apply (R.adjoint_eq_self_iff_commute _ _).mpr
    rw [R.coe_toUnits_exp]
    exact (R.commute_of_mem_cartan ht.1 X.property hY).exp_left
  have hd : ((|R.weylDiscriminant (R.exp X)| : ℝ) : ℂ) = factor P X * factor P (-X) :=
    factor_disc ht hP X ⟨_, hx⟩ rfl
  rw [show R.weylDiscriminant (R.exp X) = 0 from not_ne_iff.mp hn, abs_zero, Complex.ofReal_zero] at hd
  have hz : ∃ α ∈ P, Complex.exp (α X) = 1 := by
    rcases mul_eq_zero.mp hd.symm with h|h
    · obtain ⟨α,ha,he⟩ := Finset.prod_eq_zero_iff.mp h
      exact ⟨α,ha,(sub_eq_zero.mp he).symm⟩
    · obtain ⟨α,ha,he⟩ := Finset.prod_eq_zero_iff.mp h
      refine ⟨α,ha,?_⟩
      simpa only [map_neg, Complex.exp_neg, inv_eq_one] using (sub_eq_zero.mp he).symm
  obtain ⟨α,ha,he⟩ := hz
  have hz' : α X = 0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hX α ha).1 (hX α ha).2.le
    (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le) (he.trans Complex.exp_zero.symm)
  exact List.prod_eq_zero (List.mem_map.mpr ⟨α,(hm α).mpr ha,by simp [hz']⟩)

/-- The fixed normalization of the compact term. -/
def compactPhaseScalar (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (κ : ℂ) : ℂ :=
  (Nat.card (R.cartanWeylGroup 𝔱) : ℂ)⁻¹ * κ

theorem compactPhaseScalar_ne_zero (hI : R.IsInnerType) (ht : R.IsCompactCartan 𝔱)
    {κ : ℂ} (hκ : κ ≠ 0) : compactPhaseScalar 𝔱 κ ≠ 0 := by
  have := R.finite_cartanWeylGroup_of_thetaStable hI ht.isThetaStableCartan
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hκ

/-- The two local identities needed to match the compact Weyl term to
a reflection amplitude on the entire support of the Cartan window. -/
def compactPhaseDomain (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (L : List (𝔱 →ₗ[ℝ] ℂ))
    (W : R.lieAlgebra → ℂ) (κ : ℂ) : Set 𝔱 :=
  {X | (¬R.IsRegular (R.exp X) → compactPhaseProduct L X = 0) ∧
    (R.IsRegular (R.exp X) → W X * (|R.weylDiscriminant (R.exp X)| : ℝ) =
      κ * compactPhaseProduct L X *
        (Complex.exp (rho Δ X) * (∏ᶠ α ∈ Δ, (1 - Complex.exp (-(α X))))))}

variable [ConnectedSpace G] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {η : Measure (R.cartanSubgroup 𝔱)} [IsProbabilityMeasure η] [IsMulRightInvariant η]
  {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔱))}
  {W : R.lieAlgebra → ℂ} {κ : ℂ} {a E : 𝔱 → ℂ} {f : G → ℂ}

omit [ConnectedSpace G] in
theorem compactPhaseProduct_reflectionAmplitude (ht : R.IsCompactCartan 𝔱)
    (L : List (𝔱 →ₗ[ℝ] ℂ)) (a : 𝔱 → ℂ) (X : 𝔱) :
    reflectionAmplitude (R.compactCartanPhase 𝔱) (L.map (R.corootVector 𝔱)) a X =
      compactPhaseProduct L X * a X := by
  simp only [reflectionAmplitude, compactPhaseProduct, List.map_map, Function.comp_def,
    R.compactCartanPhase_coroot ht]

theorem compactWeylAmplitude_eq (h₀ : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    (hc : IsCompatible (R.cartanSubgroup 𝔱) μ η ν) (ha : tsupport a ⊆ compactPhaseDomain Δ L W κ)
    (hf : Continuous (fun x : R.zeroGroup => f (x : G)))
    (he : R.AgreesWithCompactCartanIntegral 𝔱 Δ μ f E) :
    (fun X => quadraticWeylWeight 𝔱 a W X *
        R.weylOrbitalExp h₀ 𝔱 ν (fun x => f (x : G)) X) =
      fun X => compactPhaseScalar 𝔱 κ * reflectionAmplitude (R.compactCartanPhase 𝔱)
        (L.map (R.corootVector 𝔱)) (a * E) X := by
  funext X
  rw [compactPhaseProduct_reflectionAmplitude ht, Pi.mul_apply, quadraticWeylWeight,
    weylOrbitalExp, compactPhaseScalar]
  by_cases hx : X ∈ tsupport a
  · by_cases hr : R.IsRegular (R.exp X)
    · have hq : cartanOrbitalIntegral 𝔱 ν (R.fullExp h₀ X) (fun x => f (x : G)) =
          ∫ x : R.zeroGroup, f ((x : G)⁻¹ * R.exp X * (x : G)) ∂μ :=
        R.cartanOrbitalIntegral_exp_eq_full h₀ ht hc X hf
      rw [he X hr, hq, ← mul_assoc, mul_assoc _ (W X), (ha hx).2 hr]
      ring
    · have hz : R.weylDiscriminant (R.exp X) = 0 := not_ne_iff.mp hr
      simp [hz,(ha hx).1 hr]
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [ConnectedSpace G] in
theorem integrable_compactReflectionAmplitude [MeasurableSpace 𝔱] [BorelSpace 𝔱]
    (ht : R.IsCompactCartan 𝔱) (L : List (𝔱 →ₗ[ℝ] ℂ)) (κ : ℂ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (he : ContDiff ℝ ∞ E)
    (τ : Measure 𝔱) [τ.IsAddHaarMeasure] :
    Integrable (fun X => compactPhaseScalar 𝔱 κ * reflectionAmplitude (R.compactCartanPhase 𝔱)
      (L.map (R.corootVector 𝔱)) (a * E) X) τ := by
  simp_rw [compactPhaseProduct_reflectionAmplitude ht]
  exact (continuous_const.mul ((continuous_compactPhaseProduct L).mul
    (ha.continuous.mul he.continuous))).integrable_of_hasCompactSupport
      hac.mul_right.mul_left.mul_left

omit [ConnectedSpace G] in
private theorem normalize_const_mul [MeasurableSpace 𝔱] (τ : Measure 𝔱) (n : ℕ)
    (B : LinearMap.BilinForm ℝ 𝔱) (c : ℂ) (a : 𝔱 → ℂ) :
    quadraticNormalize n (quadraticIntegral τ B (fun X => c * a X)) =
      fun s => c * quadraticNormalize n (quadraticIntegral τ B a) s := by
  funext s
  unfold quadraticNormalize quadraticIntegral
  simp_rw [mul_left_comm _ c, integral_const_mul]
  exact mul_left_comm _ _ _

/-- The compact Cartan limit with its Weyl scalar absorbed into the common
nonzero coefficient, before comparison with the group integral. -/
theorem compactWeylAmplitude_limit [MeasurableSpace 𝔱] [BorelSpace 𝔱]
    (hp : QuadraticStationaryPhaseStatement.{u}) (hg : ReflectionGaussianStatement.{u})
    (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hL : L.Nodup) (hm : ∀ α, α ∈ L ↔ α ∈ Δ)
    (hc : IsCompatible (R.cartanSubgroup 𝔱) μ η ν) (hκ : κ ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (ha1 : a =ᶠ[𝓝 0] 1)
    (hs : tsupport a ⊆ compactPhaseDomain Δ L W κ) (τ : Measure 𝔱) [τ.IsAddHaarMeasure] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : G → ℂ), Continuous (fun x : R.zeroGroup => f (x : G)) →
      ∀ E : 𝔱 → ℂ, ContDiff ℝ ∞ E → R.AgreesWithCompactCartanIntegral 𝔱 Δ μ f E →
      let b := fun X => quadraticWeylWeight 𝔱 a W X *
        R.weylOrbitalExp h₀ 𝔱 ν (fun x => f (x : G)) X
      Integrable b τ ∧ Tendsto (dilationDifference (2 * L.length)
        (quadraticNormalize (2 * L.length + LieAlgebra.rank ℝ R.lieAlgebra)
          (quadraticIntegral τ (R.compactCartanPhase 𝔱) b)))
        (𝓝[>] 0) (𝓝 (c * L.foldr (fun α (g : 𝔱 → ℂ) X =>
          deriv (fun s : ℝ => g (X + s • R.corootVector 𝔱 α)) 0) E 0)) := by
  obtain ⟨c,hc0,hlim⟩ := R.compactCartanPhase_limit hp hg hI ht hΔ hL hm τ
  refine ⟨compactPhaseScalar 𝔱 κ * c, mul_ne_zero (compactPhaseScalar_ne_zero hI ht hκ) hc0, ?_⟩
  intro f hf E hE he b
  unfold b
  rw [compactWeylAmplitude_eq h₀ ht hc hs hf he]
  refine ⟨integrable_compactReflectionAmplitude ht L κ ha hac hE τ, dilationDifference.tendsto _ ?_⟩
  have heq : a * E =ᶠ[𝓝 0] E := by
    filter_upwards [ha1] with X hx
    simp [hx]
  have h := (hlim (a * E) E (ha.mul hE) hac.mul_right heq).const_mul (compactPhaseScalar 𝔱 κ)
  rw [R.finrank_cartan_eq_rank ht.1] at h
  rw [normalize_const_mul, mul_assoc]
  exact h

end Langlands.RealReductive.RealReductiveGroup
