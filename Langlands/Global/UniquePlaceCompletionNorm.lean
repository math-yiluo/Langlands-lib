import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Langlands.Global.Factors.HeckeDivisorNorm
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Global.IntegralFiniteAdeles

/-!
# Continuous automorphisms of a discretely normed field are isometries

`norm_map_eq_of_continuous` : on a normed field whose nonzero norms are the integer powers of
some `q > 1`, with an element of norm `q⁻¹`, every ring automorphism `θ` such that `θ` and
`θ⁻¹` are continuous preserves the norm. The proof uses only that `‖x‖ < 1` exactly when
`xᵏ → 0`, which is a topological condition.

`norm_tensorUniqueCompletion_congr` : at a finite place `v` of `F` with exactly one place `w`
of `E` above it, the identification `F_v ⊗_F E ≅ E_w` carries `id ⊗ σ` to a norm-preserving
map: `‖h ((id ⊗ σ) a)‖ = ‖h a‖` for every `F`-algebra automorphism `σ` of `E`.
-/

noncomputable section

open Filter Topology

namespace Langlands.Global

section Abstract

variable {K : Type*} [NormedField K]

/-- A ring automorphism with continuous inverse and continuous direct map sends elements of
norm `< 1` to elements of norm `< 1`. -/
theorem norm_map_lt_one_of_continuous (θ : K ≃+* K) (hθ : Continuous θ) {x : K}
    (hx : ‖x‖ < 1) : ‖θ x‖ < 1 := by
  have ht : Tendsto (fun k : ℕ => x ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hx
  have ht' : Tendsto (fun k : ℕ => θ (x ^ k)) atTop (𝓝 (θ 0)) :=
    (hθ.tendsto 0).comp ht
  rw [map_zero] at ht'
  simp only [map_pow] at ht'
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp ht'

theorem norm_map_lt_one_iff_of_continuous (θ : K ≃+* K) (hθ : Continuous θ)
    (hθ' : Continuous θ.symm) (x : K) : ‖θ x‖ < 1 ↔ ‖x‖ < 1 := by
  refine ⟨fun h => ?_, norm_map_lt_one_of_continuous θ hθ⟩
  simpa using norm_map_lt_one_of_continuous θ.symm hθ' h

/-- Such an automorphism preserves the strict order of norms. -/
theorem norm_map_lt_norm_map_iff_of_continuous (θ : K ≃+* K) (hθ : Continuous θ)
    (hθ' : Continuous θ.symm) (x : K) {y : K} (hy : y ≠ 0) :
    ‖θ x‖ < ‖θ y‖ ↔ ‖x‖ < ‖y‖ := by
  have hy' : θ y ≠ 0 := (map_ne_zero θ).mpr hy
  have h1 : ‖x‖ < ‖y‖ ↔ ‖x / y‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hy)]
  have h2 : ‖θ x‖ < ‖θ y‖ ↔ ‖θ (x / y)‖ < 1 := by
    rw [map_div₀, norm_div, div_lt_one (norm_pos_iff.mpr hy')]
  rw [h1, h2, norm_map_lt_one_iff_of_continuous θ hθ hθ']

variable {q : ℝ} (hq : 1 < q) (hdisc : ∀ x : K, x ≠ 0 → ∃ k : ℤ, ‖x‖ = q ^ k)
include hq hdisc

/-- With discrete norms, a nonzero element of norm `< 1` has norm at most `q⁻¹`. -/
theorem norm_le_inv_of_norm_lt_one {x : K} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) : ‖x‖ ≤ q⁻¹ := by
  obtain ⟨k, hk⟩ := hdisc x hx0
  have hk' : k < 0 := by
    by_contra h
    rw [not_lt] at h
    have : (1 : ℝ) ≤ q ^ k := one_le_zpow₀ hq.le h
    linarith
  rw [hk, ← zpow_neg_one]
  exact zpow_le_zpow_right₀ hq.le (by omega)

/-- **Continuous automorphisms of a discretely normed field are isometries.** -/
theorem norm_map_eq_of_continuous {ϖ : K} (hϖ : ‖ϖ‖ = q⁻¹) (θ : K ≃+* K) (hθ : Continuous θ)
    (hθ' : Continuous θ.symm) (x : K) : ‖θ x‖ = ‖x‖ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hϖ
    exact (inv_pos.mpr hq0).ne' hϖ.symm
  have hϖ1 : ‖ϖ‖ < 1 := by rw [hϖ]; exact inv_lt_one_of_one_lt₀ hq
  -- the image of `ϖ` has norm `q⁻¹`
  have hθϖ : ‖θ ϖ‖ = q⁻¹ := by
    apply le_antisymm
    · exact norm_le_inv_of_norm_lt_one hq hdisc ((map_ne_zero θ).mpr hϖ0)
        (norm_map_lt_one_of_continuous θ hθ hϖ1)
    · have hϖ'1 : ‖θ.symm ϖ‖ < 1 := norm_map_lt_one_of_continuous θ.symm hθ' hϖ1
      have hϖ'0 : θ.symm ϖ ≠ 0 := (map_ne_zero θ.symm).mpr hϖ0
      have hle : ‖θ.symm ϖ‖ ≤ ‖ϖ‖ := by
        rw [hϖ]; exact norm_le_inv_of_norm_lt_one hq hdisc hϖ'0 hϖ'1
      have hnlt : ¬ ‖θ ϖ‖ < ‖θ (θ.symm ϖ)‖ := by
        rw [norm_map_lt_norm_map_iff_of_continuous θ hθ hθ' _ hϖ'0]
        exact not_lt.mpr hle
      rw [RingEquiv.apply_symm_apply] at hnlt
      rw [← hϖ]
      exact not_lt.mp hnlt
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  obtain ⟨k, hk⟩ := hdisc x hx0
  let y : K := ϖ ^ (-k)
  have hy0 : y ≠ 0 := zpow_ne_zero _ hϖ0
  have hy : ‖y‖ = q ^ k := by
    simp only [y, norm_zpow, hϖ, inv_zpow', neg_neg]
  have hθy : ‖θ y‖ = q ^ k := by
    simp only [y, map_zpow₀, norm_zpow, hθϖ, inv_zpow', neg_neg]
  have h1 : ¬ ‖θ x‖ < ‖θ y‖ := by
    rw [norm_map_lt_norm_map_iff_of_continuous θ hθ hθ' _ hy0, hk, hy]; exact lt_irrefl _
  have h2 : ¬ ‖θ y‖ < ‖θ x‖ := by
    rw [norm_map_lt_norm_map_iff_of_continuous θ hθ hθ' _ hx0, hk, hy]; exact lt_irrefl _
  rw [hk, ← hθy]
  exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)

end Abstract

section FiniteCompletion

open IsDedekindDomain
open scoped WithZero NumberField

variable {K : Type*} [Field K] [NumberField K] (w : FinitePlace K)

theorem one_lt_absNorm_real : 1 < (Ideal.absNorm w.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w

/-- Nonzero norms of a finite completion are `N(w)^{-ord}`. -/
theorem finiteCompletion_norm_eq_zpow (x : FiniteCompletion K w) (hx : x ≠ 0) :
    ‖x‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-(CompletionPadic.topologicalData w).ord x) :=
  HeckeDivisor.local_norm_eq w (Units.mk0 x hx)

/-- The norm-one units of a finite completion form a compact set. -/
theorem isCompact_norm_eq_one_units :
    IsCompact {x : (FiniteCompletion K w)ˣ | ‖(x : FiniteCompletion K w)‖ = 1} := by
  rw [Units.isOpenEmbedding_val.isInducing.isCompact_iff]
  have himg : Units.val '' {x : (FiniteCompletion K w)ˣ | ‖(x : FiniteCompletion K w)‖ = 1} =
      {x : FiniteCompletion K w | ‖x‖ = 1} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h
        change ‖x‖ = 1 at hx
        rw [h, norm_zero] at hx
        exact zero_ne_one hx
      exact ⟨Units.mk0 x hx0, hx, rfl⟩
  rw [himg]
  refine (Langlands.Global.isCompact_adicCompletionIntegers K w).of_isClosed_subset
    (isClosed_eq continuous_norm continuous_const) ?_
  intro x hx
  have hv : (Valued.v : Valuation (w.adicCompletion K) ℤᵐ⁰) x = 1 :=
    (Valued.toNormedField.norm_eq_one_iff (Γ₀ := ℤᵐ⁰)).mp hx
  exact (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 K) (K := K) (v := w)).mpr hv.le

end FiniteCompletion

section TensorCompletion

open IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

variable {F : Type*} {E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (v : FinitePlace F) (w : AdelicFunctoriality.FinitePlacesAbove E v)
  (hw : ∀ w' : AdelicFunctoriality.FinitePlacesAbove E v, w' = w)

/-- **Norm invariance of `id ⊗ σ`.** At a finite place `v` of `F` with exactly one place `w` of
`E` above it, `‖h ((id ⊗ σ) a)‖ = ‖h a‖` for `h : F_v ⊗_F E ≅ E_w` and every
`σ ∈ Aut(E/F)`. -/
theorem norm_tensorUniqueCompletion_congr (σ : E ≃ₐ[F] E) (a : v.adicCompletion F ⊗[F] E) :
    letI := moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
    ‖BaseChange.tensorUniqueCompletion v w hw
        (Algebra.TensorProduct.congr (AlgEquiv.refl : v.adicCompletion F ≃ₐ[v.adicCompletion F] _)
          σ a)‖ =
      ‖BaseChange.tensorUniqueCompletion v w hw a‖ := by
  let _ := moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  have _ : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  have _ := ModuleTopology.continuousAdd (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  have _ := ModuleTopology.continuousSMul (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  let e := BaseChange.tensorUniqueCompletion v w hw
  obtain ⟨he, he'⟩ := BaseChange.tensorUniqueCompletion_bicontinuous v w hw
  let σv : v.adicCompletion F ⊗[F] E ≃ₐ[v.adicCompletion F] v.adicCompletion F ⊗[F] E :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hσ : Continuous σv := IsModuleTopology.continuous_of_linearMap σv.toLinearMap
  have hσ' : Continuous σv.symm := IsModuleTopology.continuous_of_linearMap σv.symm.toLinearMap
  let θ : w.1.adicCompletion E ≃+* w.1.adicCompletion E :=
    (e.toRingEquiv.symm.trans σv.toRingEquiv).trans e.toRingEquiv
  have hθ : Continuous θ := by
    change Continuous fun x => e (σv (e.symm x))
    exact he.comp (hσ.comp he')
  have hθ' : Continuous θ.symm := by
    change Continuous fun x => e (σv.symm (e.symm x))
    exact he.comp (hσ'.comp he')
  have hq := one_lt_absNorm_real w.1
  have hdisc : ∀ x : w.1.adicCompletion E, x ≠ 0 →
      ∃ k : ℤ, ‖x‖ = (Ideal.absNorm w.1.asIdeal : ℝ) ^ k := fun x hx =>
    ⟨_, finiteCompletion_norm_eq_zpow w.1 x hx⟩
  have hϖ := HeckeEulerProduct.norm_uniformizerUnit w.1
  have h := norm_map_eq_of_continuous hq hdisc hϖ θ hθ hθ' (e a)
  have hθa : θ (e a) = e (σv a) := by
    change e (σv (e.symm (e a))) = e (σv a)
    rw [AlgEquiv.symm_apply_apply]
  rw [hθa] at h
  exact h

end TensorCompletion

end Langlands.Global
