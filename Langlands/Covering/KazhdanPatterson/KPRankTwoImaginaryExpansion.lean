import Langlands.Covering.KazhdanPatterson.KPRankTwoGramRegularity
import Langlands.Analysis.PolynomialExponentialRemainderDecay
import Langlands.Analysis.PolynomialExponentialArithmetic
import Langlands.Analysis.PolynomialExponentialLimitLoose

noncomputable section
open Filter Langlands.Analysis
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.RankTwoMoments


/-- On the open ray above `R₀`, `f` is a polynomial exponential with imaginary exponents. -/
def ImaginaryExpansion (R₀ : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ (l : ℕ) (p : ℝ → ℂ), IsPolyExpWithin {ℓ : ℝ →ₗ[ℝ] ℂ | (ℓ 1).re = 0} l p ∧ ∀ R, R₀ < R → f R = p R

variable {R₀ : ℝ} {f : ℝ → ℂ}

theorem ImaginaryExpansion.of_ray {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {p : V → ℂ} (Y : V) (hp : IsPolyExpWithin A l p)
    (hA : ∀ ℓ ∈ A, (ℓ Y).re = 0) (hf : ∀ R, R₀ < R → f R = p (R • Y)) :
    ImaginaryExpansion R₀ f := by
  let L : ℝ →ₗ[ℝ] V := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight Y
  refine ⟨l, p ∘ L, (hp.comp_linear L).mono_exponents ?_, hf⟩
  rintro _ ⟨ℓ, hℓ, rfl⟩
  change (ℓ ((1 : ℝ) • Y)).re = 0
  rw [one_smul, hA ℓ hℓ]

/-- A polynomial exponential with imaginary exponents cannot decay along a ray unless
it vanishes there. Sample a unit-step progression starting at the point in question. -/
theorem ImaginaryExpansion.eq_zero (h : ImaginaryExpansion R₀ f)
    (hf : Tendsto f atTop (𝓝 0)) (R : ℝ) (hR : R₀ < R) : f R = 0 := by
  obtain ⟨l, p, hp, he⟩ := h
  obtain ⟨n, w, -, hw, hz⟩ := hp.exists_seqShift_annihilator R 1
  have hu : ∀ c ∈ List.ofFn w, ‖c‖ = 1 := by
    intro c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨ℓ, hℓ, hwj⟩ := hw j
    rw [hwj, Complex.norm_exp, show (ℓ 1).re = 0 from hℓ, Real.exp_zero]
  have ht : Tendsto (fun m : ℕ => p (R + (m : ℝ) • (1 : ℝ))) atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ => R + (m : ℝ) • (1 : ℝ)) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (b - R))] with m hm
      simpa [add_comm] using sub_le_iff_le_add.mp (show b - R ≤ (m : ℝ) from hm)
    exact (hf.congr' ((eventually_gt_atTop R₀).mono he)).comp htop
  have hn := norm_le_of_aeval_seqShift_prod_eq (List.ofFn w) hu ht (ρ := 0) le_rfl
    zero_lt_one 0 0 le_rfl hz (by simp) 0
  rw [he R hR]
  simpa using hn

private theorem imaginary_wave (s : ℝ) (d : ℂ) : IsPolyExpWithin {ℓ : ℝ →ₗ[ℝ] ℂ | (ℓ 1).re = 0} 1
    (fun R => d * Complex.exp (2 * π * Complex.I * (↑(R / π) : ℂ) * s)) := by
  let L : ℝ →ₗ[ℝ] ℂ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (2 * Complex.I * s)
  have hL : L ∈ {ℓ : ℝ →ₗ[ℝ] ℂ | (ℓ 1).re = 0} := by
    change ((1 : ℝ) • (2 * Complex.I * s)).re = 0
    simp
  refine (isPolyExpWithin_const_mul_exp hL d).congr fun R => ?_
  change d * Complex.exp (R • (2 * Complex.I * s)) = _
  rw [Complex.real_smul, Complex.ofReal_div]
  congr 2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem negative_main (s : ℝ) (a b : ℂ) (u v : ℝ → ℂ) : IsPolyExpWithin {ℓ : ℝ →ₗ[ℝ] ℂ | (ℓ 1).re = 0} 4
    (fun R => -(2 * R * a + b + π * pairedPole u v (R / π) s)) := by
  have hlin : IsPolyExpWithin {ℓ : ℝ →ₗ[ℝ] ℂ | (ℓ 1).re = 0} 2 (fun R => -(2 * R * a + b)) := by
    let p := fun R : ℝ => -(2 * R * a + b)
    have hp : p ∈ Langlands.Global.polynomialFunctions ℝ 1 := by
      have hm := PolyExpLimit.form_mem_pol (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      have hc := PolyExpLimit.const_mem_pol (V := ℝ) 1 b
      convert Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ (2 * a) hm) hc) using 1
      funext R
      simp [p]
      ring
    exact ⟨1, fun _ => 0, fun _ => 1, fun _ => p, by simp, fun _ => hp, by simp, by simp [p]⟩
  let z : ℂ := 2 * π * Complex.I * s
  refine ((hlin.add (imaginary_wave s (-π * u s / z))).add
    (imaginary_wave (-s) (π * v s / z))).congr fun R => ?_
  simp only [pairedPole, Complex.ofReal_neg, mul_neg, z]
  ring

/-- The compact estimate becomes an exact identity on the entire ray of the imaginary
expansion, independently of the constants in the compact estimate. -/
theorem CompactDiagonal.exact_of_imaginary {P : ℝ → ℝ → ℝ → ℂ} {a b c d : ℝ → ℝ → ℂ}
    (h : CompactDiagonal P a b c d) (s : ℝ) (hs : s ≠ 0)
    (hp : ImaginaryExpansion R₀ (fun R => P R s s)) (R : ℝ) (hR : R₀ < R) :
    P R s s = 2 * R * a s s + (deriv (fun x => a x s) s - deriv (fun x => b x s) s) / Complex.I +
      π * pairedPole (fun x => c x x) (fun x => d x x) (R / π) s := by
  obtain ⟨l, p, hpe, heq⟩ := hp
  let B := (deriv (fun x => a x s) s - deriv (fun x => b x s) s) / Complex.I
  let m := fun r : ℝ => 2 * r * a s s + B + π * pairedPole (fun x => c x x) (fun x => d x x) (r / π) s
  have he : ImaginaryExpansion R₀ (fun r => P r s s - m r) := by
    refine ⟨l + 4, _, hpe.add (negative_main s (a s s) B (fun x => c x x) (fun x => d x x)), ?_⟩
    intro r hr
    dsimp only at heq ⊢
    rw [heq r hr, sub_eq_add_neg]
  obtain ⟨δ, C, hδ, herr⟩ := h.2.2 |s|
  have ht : Tendsto (fun r : ℝ => C * Real.exp (-(δ * r))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C
  exact sub_eq_zero.mp (he.eq_zero (squeeze_zero_norm' (herr.mono fun r hr => hr s le_rfl hs) ht) R hR)

end Langlands.KazhdanPatterson.RankTwoMoments
