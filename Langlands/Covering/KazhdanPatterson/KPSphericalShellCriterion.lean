import Langlands.Covering.KazhdanPatterson.KPSphericalRootAverage

/-! # Reduction of the permutation recursion to a pointwise shell law -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  GeneralLinear.Iwasawa GeneralLinear.TorusConjugateIntegral Conductor Multiplicative
  Filter MeasureTheory

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "P" => MonoidHom.ker (reduction (Valuation.integer (ValuativeRel.valuation F)) m)
local notation "q" => (LocalField.residueCardinality F : ℂ)
local notation "D" => ((M.ϖ ^ (M.n : ℤ) : Fˣ) : F)

/-- The two-cell shell condition at permutation representatives of increasing length. -/
def HasRootShellLaw : Prop :=
  ∀ (b : SphericalDominantExponents m) (U : Subgroup K) [U.FiniteIndex] [U.Normal],
    U ≤ M.cartanStabilizer b → ∀ (i j : Fin (m+1)) (h : i.val + 1 = j.val)
      (w : Equiv.Perm (Fin (m+1))), w⁻¹ i < w⁻¹ j →
    ∀ z : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ, z (ofAdd 1) = M.χ M.tC →
      RootShellLaw M.n D (z (latticeRoot i j) : ℂ)
        (M.permAverage b U z (simpleReflection i j * w)) (M.permAverage b U z w)
        (M.rootAverage b U h z (integralPerm v w))

variable (ho : FML.ord F (M.ϖ : F) = 1) (hlaw : M.HasRootShellLaw)
  {i j : Fin (m+1)} (h : i.val + 1 = j.val)
  (z : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)

local notation "ω" => z * latticeModulus M

include ho hlaw hz in
lemma truncatedRoot_one_of_shell [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] : ∀ᶠ l in atTop, M.truncatedRoot h μ z 1 l =
      integerVolume μ * (1 - q⁻¹ * (z (latticeRoot i j) : ℂ)) := by
  let b : SphericalDominantExponents m := ⟨0, antitone_const, rfl⟩
  have hb : ofAdd b.val = 1 := rfl
  have ht : torus M.ϖ (M.n • b.val) = 1 := by
    apply Units.ext
    simp [torus_val, show b.val = 0 from rfl]
  have hu : (⊤ : Subgroup K) ≤ M.cartanStabilizer b := by
    intro k _
    exact (mem_conjIntegral v _).mpr ⟨k.property, by rw [ht, inv_one, one_mul, mul_one]; exact k.property⟩
  have hf : M.cartanFactor b = 1 := by rw [← M.latticeModulus_dominant ho, hb, map_one]; rfl
  have hω := M.mul_modulus_scalar z hz
  have hs := M.isSemiSpherical_sphericalVector ω hω
  have hv : M.sphericalVector ω 1 = 1 := by simpa using M.sphericalVector_apply ω hω 1 1 1 1
  have ha (k : K) (g : E) : M.translatedAverage b ⊤ z k g = M.sphericalVector ω g := by
    unfold translatedAverage
    simp only [hb, map_one, mul_one, hf, div_one, hs.mul_κ, sphericalFiniteAverage.const]
  have hp (w : Equiv.Perm (Fin (m+1))) : M.permAverage b ⊤ z w = 1 := by
    rw [permAverage, ← M.translatedAverage_one, ha, hv]
  have hr : M.rootAverage b ⊤ h z (integralPerm v 1) = M.rootValueAt h ω 1 := by
    funext x
    rw [rootAverage, ha, rootValueAt, mul_one]
  have h0 := hlaw b ⊤ hu i j h 1 (by simpa using lt_of_succ h) z hz
  rw [hp, hp, hr] at h0
  have hc := M.continuous_rootAverage b ⊤ h z hz (integralPerm v 1)
  rw [hr] at hc
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with l hl
  rw [truncatedRoot, h0.ballDifference_eq μ (Nat.pos_of_ne_zero M.n_ne_zero)
    (ord_power_uniformizer ho _) (fun _ => hc.continuousOn.integrableOn_compact (isCompact_orderBall _)) hl]
  ring

include ho hlaw in
theorem recursion_of_shell : M.HasSphericalRecursion := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  let : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  intro b U _ _ hU i j h w hw z hz
  have he := M.eventually_ballDifference_rootAverage b U h z hz μ ho _
    (M.truncatedRoot_one_of_shell ho hlaw h z hz μ) (integralPerm v w)
  obtain ⟨l, hl, hle⟩ := (he.and (eventually_ge_atTop (0 : ℤ))).exists
  have hc := M.continuous_rootAverage b U h z hz (integralPerm v w)
  rw [(hlaw b U hU i j h w hw z hz).ballDifference_eq μ (Nat.pos_of_ne_zero M.n_ne_zero)
    (ord_power_uniformizer ho _) (fun _ => hc.continuousOn.integrableOn_compact (isCompact_orderBall _)) hle,
    mul_assoc (integerVolume μ)] at hl
  exact mul_left_cancel₀ (integerVolume_ne_zero μ) hl

end Langlands.KazhdanPatterson.CoverSphericalModel
