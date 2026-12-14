import Langlands.Covering.KazhdanPatterson.KPRegularStarLocalValue
import Langlands.Covering.KazhdanPatterson.KPRegularPowerBranches
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.JacquetLanglands.LocalValueComparison

/-! # The dual of star pullback on regular tests -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Langlands.KazhdanPatterson

open JacquetLanglands MeasureTheory HarmonicAnalysis Set
open NormalizedTwoCocycle.Extension (projection projection_inl inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "G" => GeneralLinear r F
set_option hygiene false in
local notation "E" => (σ).Extension

/-- The coefficient sum and Weyl ratio define a linear map on functions,
without a support restriction. -/
def kpStarPullbackLinear : (E → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun := kpStarPullback hn κ H c ε
  map_add' f g := by
    funext x
    simp only [kpStarPullback, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, add_div]
  map_smul' z f := by
    funext x
    simp only [kpStarPullback, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    ring

theorem kpStarPullbackLinear_translate (a : rootsOfUnity n F) (f : E → ℂ) :
    kpStarPullbackLinear hn κ H c ε (fun y => f ((inl σ a)⁻¹ * y)) =
      (ε.val a : ℂ) • kpStarPullbackLinear hn κ H c ε f := by
  funext x
  let s := kpTwistedStarMap hn κ H c x
  have hw : (∑ b : rootsOfUnity n F, f ((inl σ a)⁻¹ * (inl σ b * s)) * (ε.val b : ℂ)) =
      (ε.val a : ℂ) * ∑ b : rootsOfUnity n F, f (inl σ b * s) * (ε.val b : ℂ) := by
    rw [Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro b
    simp only [show Equiv.mulLeft a b = a * b from rfl, map_mul, Units.val_mul, mul_assoc, inv_mul_cancel_left]
    ring
  change (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
    (∑ b : rootsOfUnity n F, f ((inl σ a)⁻¹ * (inl σ b * s)) * (ε.val b : ℂ)) /
      (kpWeylDiscriminantFactor x : ℂ) = (ε.val a : ℂ) * kpStarPullback hn κ H c ε f x
  rw [hw]
  unfold s kpStarPullback
  ring

section Dual

variable [TopologicalSpace (κ.pointwiseMul (determinantTwist H c)).Extension] (Θ : Distribution (GeneralLinear r F))

private def extendLinear : (G → ℂ) →ₗ[ℂ] ℂ := Classical.choose (LinearMap.exists_extend Θ)

/-- An algebraic extension of the dual star pullback. Only its restriction to
regular tests is determined by the input distribution. -/
def kpRegularStarDual : Distribution E :=
  (extendLinear Θ).comp ((kpStarPullbackLinear hn κ H c ε).comp (schwartzBruhatSubmodule E).subtype)

theorem kpRegularStarDual_apply (ft : SchwartzBruhat E) (f : SchwartzBruhat G)
    (hf : ∀ x, f x = kpStarPullback hn κ H c ε ft x) :
    kpRegularStarDual hn κ H c ε Θ ft = Θ f := by
  change extendLinear Θ (kpStarPullback hn κ H c ε ft) = _
  rw [← funext hf]
  have he := Classical.choose_spec (LinearMap.exists_extend Θ)
  exact DFunLike.congr_fun he f

theorem kpRegularStarDual_translate [IsTopologicalGroup E] (a : rootsOfUnity n F)
    (ft : SchwartzBruhat E) :
    kpRegularStarDual hn κ H c ε Θ (Hecke.TestFunction.leftTranslate (inl σ a) ft) =
      (ε.val a : ℂ) * kpRegularStarDual hn κ H c ε Θ ft := by
  change extendLinear Θ (kpStarPullbackLinear hn κ H c ε (fun y => ft ((inl σ a)⁻¹ * y))) = _
  rw [kpStarPullbackLinear_translate, map_smul, smul_eq_mul]
  rfl

end Dual

/-- The extension is locally zero over a regular nonpower, since the finite
branch decomposition of the power map is then empty. -/
theorem kpRegularStarDual_nonpower [CharZero F] (D : LocalSplitData (projection σ)) :
    letI := D.topology
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (ν : Measure E) (Θ : Distribution G) (C : ℂ) (g : E),
    IsRegularSemisimple (projection σ g) → (∀ x : G, x ^ n ≠ projection σ g) →
    HasLocalValue ν (C • kpRegularStarDual hn κ H c ε Θ) g 0 := by
  let := D.topology
  intro _ _ _ μ _ _ ν Θ C g hg hpow
  obtain ⟨_, V, U, ho, hv, he, _⟩ := kpRegularPowerBranches hn (projection σ g) hg μ
    (fun _ => Set.univ) (fun _ => Filter.univ_mem)
  refine ⟨projection σ ⁻¹' V, ho.preimage D.continuous_projection, hv, ?_⟩
  intro ft hft
  have hz : ∀ x : G, (0 : SchwartzBruhat G) x = kpStarPullback hn κ H c ε ft x := by
    intro x
    have h : ∀ b, ft (inl σ b * kpTwistedStarMap hn κ H c x) = 0 := by
      intro b
      by_contra hb
      have hx : projection σ (inl σ b * kpTwistedStarMap hn κ H c x) ∈ V := hft hb
      rw [map_mul, projection_inl, one_mul, projection_kpTwistedStarMap] at hx
      have hx' : x ∈ (· ^ n) ⁻¹' V := hx
      rw [he] at hx'
      obtain ⟨t, _⟩ := mem_iUnion.mp hx'
      exact hpow t.val t.property
    simp [kpStarPullback, h]
  rw [LinearMap.smul_apply, kpRegularStarDual_apply hn κ H c ε Θ ft 0 hz, map_zero,
    smul_zero, zero_mul]

/-- Translation of local values for a distribution transforming by a scalar. -/
theorem kpLocalValue_mul_left {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    [ν.IsMulLeftInvariant] {T : Distribution X} {g z : X} {b a : ℂ}
    (h : HasLocalValue ν T g b)
    (hz : ∀ f, T (Hecke.TestFunction.leftTranslate z f) = a * T f) :
    HasLocalValue ν T (z * g) (a * b) := by
  obtain ⟨U, hU, hg, hvalue⟩ := h
  refine ⟨(fun x => z⁻¹ * x) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id),
    by simpa using hg, ?_⟩
  intro f hf
  let k := Hecke.TestFunction.leftTranslate z⁻¹ f
  have hk : Function.support (k : X → ℂ) ⊆ U := by
    intro x hx
    have hzx : z * x ∈ Function.support (f : X → ℂ) := by
      simpa only [Function.mem_support, k, Hecke.TestFunction.leftTranslate_apply, inv_inv]
        using hx
    have hx' : z⁻¹ * (z * x) ∈ U := hf hzx
    simpa using hx'
  have ht : Hecke.TestFunction.leftTranslate z k = f := by
    ext x
    simp [k]
  have hd := hz k
  rw [ht, hvalue k hk] at hd
  simpa only [k, Hecke.TestFunction.leftTranslate_apply, inv_inv,
    integral_mul_left_eq_self, mul_assoc] using hd

end Langlands.KazhdanPatterson
