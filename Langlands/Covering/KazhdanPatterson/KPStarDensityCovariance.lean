import Langlands.Covering.KazhdanPatterson.KPRegularStarDistribution
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation

/-! # Covariance of densities given by a weighted power fibre -/

noncomputable section
namespace Langlands.KazhdanPatterson

open JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl inl_injective sectionMap)
open private conjugate_inl_mul from Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
attribute [local instance] trivialCoefficientAction

private theorem power_conj {G : Type*} [Group G] {n : ℕ} (u x : G) :
    (u⁻¹ * x * u) ^ n = u⁻¹ * x ^ n * u := by
  simpa only [inv_inv] using (conj_pow (a := u⁻¹) (b := x) (i := n))

private theorem conj_fiber_sum {n : ℕ} {G : Type*} [Group G] (g x : G) (f : G → ℂ) :
    (∑ᶠ (t : G) (_ : t ^ n = (g⁻¹ * x * g) ^ n), f t) =
      ∑ᶠ (t : G) (_ : t ^ n = x ^ n), f (g⁻¹ * t * g) := by
  let e := MulAut.conj g⁻¹
  have he (t : G) : g⁻¹ * t * g = e t := by simp [e]
  rw [he x, ← finsum_comp_equiv e.toEquiv]
  change (∑ᶠ (t : G) (_ : e t ^ n = e x ^ n), f (e t)) = _
  simp only [← map_pow, e.injective.eq_iff, he]

theorem kpTwistedStarLiftRatio_conj {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) {x t : GeneralLinear r F} (ht : t ^ n = x ^ n)
    (u : GeneralLinear r F) :
    kpTwistedStarLiftRatio hn κ H c (u⁻¹ * x * u) (u⁻¹ * t * u) = kpTwistedStarLiftRatio hn κ H c x t := by
  let σ := κ.pointwiseMul (determinantTwist H c)
  have h : (u⁻¹ * t * u) ^ n = (u⁻¹ * x * u) ^ n := by rw [power_conj, power_conj, ht]
  apply inl_injective σ
  apply mul_right_cancel (b := kpTwistedStarMap hn κ H c (u⁻¹ * t * u))
  rw [inl_mul_kpTwistedStarLiftRatio hn κ H c h, kpTwistedStarMap_conj, kpTwistedStarMap_conj,
    ← conjugate_inl_mul, inl_mul_kpTwistedStarLiftRatio hn κ H c ht]

def KPStarDensityCovarianceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (b : GeneralLinear r F → ℂ) (θ : σ.Extension → ℂ),
      (∀ t, IsRegularSemisimple t → ∀ u, b (u⁻¹ * t * u) = b t) →
      (∀ δ, IsRegularSemisimple (projection σ δ) → ∀ a, θ (inl σ a * δ) = (ε.val a : ℂ) * θ δ) →
      (∀ δ, IsRegularSemisimple (projection σ δ) → (¬ ∃ x, x ^ n = projection σ δ) → θ δ = 0) →
      (∀ x, IsRegularSemisimple (x ^ n) →
        (kpWeylDiscriminantFactor (x ^ n) : ℂ) * θ (kpTwistedStarMap hn κ H c x) =
        ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
          (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ)) →
      ∀ δ, IsRegularSemisimple (projection σ δ) → ∀ u : σ.Extension,
        ∀ a, θ (inl σ a * (u⁻¹ * δ * u)) = (ε.val a : ℂ) * θ δ

set_option maxHeartbeats 800000 in
theorem kpStarDensityCovariance : KPStarDensityCovarianceStatement := by
  intro F _ _ _ _ r n hn κ H c ε σ b θ hb ha h0 h δ hδ u a
  let p := projection σ
  have hu : IsRegularSemisimple (p (u⁻¹ * δ * u)) := by
    rw [map_mul, map_mul, map_inv]
    exact isRegularSemisimple_conj hδ _
  rw [ha _ hu]
  congr 1
  by_cases hp : ∃ x, x ^ n = p δ
  case neg =>
    rw [h0 _ hδ hp]
    apply h0 _ hu
    rintro ⟨x,hx⟩
    apply hp
    rw [map_mul, map_mul, map_inv] at hx
    refine ⟨((p u)⁻¹)⁻¹ * x * (p u)⁻¹, ?_⟩
    rw [power_conj, hx, inv_inv]
    unfold p
    group
  obtain ⟨x,hx⟩ := hp
  let S := kpTwistedStarMap hn κ H c
  have hr : IsRegularSemisimple (x ^ n) := hx.symm ▸ hδ
  have hk : δ * (S x)⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show p (S x) = x ^ n from
      projection_kpTwistedStarMap hn κ H c x, hx, mul_inv_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨z,hz⟩ := hk
  have he : inl σ z * S x = δ := by rw [hz, inv_mul_cancel_right]
  have hc : u⁻¹ * S x * u = S ((p u)⁻¹ * x * p u) := by
    unfold S p
    rw [kpTwistedStarMap_conj, sectionMap_inv_mul_mul_eq_of_projection]
  have hr' : IsRegularSemisimple (((p u)⁻¹ * x * p u) ^ n) := by
    rw [power_conj]
    exact isRegularSemisimple_conj hr _
  have hS (t : GeneralLinear r F) (ht : IsRegularSemisimple (t ^ n)) :
      IsRegularSemisimple (projection σ (S t)) := by
    rw [show projection σ (S t) = t ^ n from projection_kpTwistedStarMap hn κ H c t]
    exact ht
  rw [← he, conjugate_inl_mul, hc, ha _ (hS _ hr'), ha _ (hS _ hr)]
  congr 1
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hr).ne')
  have h' := h _ hr'
  rw [power_conj, kpWeylDiscriminantFactor_conj] at h'
  rw [h', h _ hr]
  simp_rw [← power_conj (n := n) (p u) x]
  rw [conj_fiber_sum]
  apply finsum_congr
  intro t
  apply finsum_congr
  intro ht
  have ht' : IsRegularSemisimple (t ^ n) := by rw [ht]; exact hr
  rw [kpWeylDiscriminantFactor_conj, hb _ (kpRegular_of_regular_pow ht'),
    kpTwistedStarLiftRatio_conj hn κ H c ht]

#check KPStarDensityCovarianceStatement
end Langlands.KazhdanPatterson
