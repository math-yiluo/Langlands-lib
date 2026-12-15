import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationNorm
import Langlands.Shimura.Unitary.HarrisScalarLocalNorm
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.AdelicFunctoriality.NormReduction

/-! # The unramified quadratic norm test at the distinguished prime -/

noncomputable section
open NumberField IsDedekindDomain Langlands.CentralSimple Langlands.Global.AdelicFunctoriality
open scoped WithZero TensorProduct NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzDual KottwitzUnramified KottwitzLocal

variable (p : ℕ) [Fact p.Prime]
attribute [local instance 2500] HeightOneSpectrum.instAlgebraAdicCompletion

/-- The additive order of a rational unit in the rational completion. -/
def rationalOrder (x : ℚˣ) : ℤ :=
  -WithZero.log (Valued.v (algebraMap ℚ (BaseField p) x.val) : ℤᵐ⁰)

variable {p} {L : Type} [Field L] [NumberField L]
local notation "v₀" => rationalPrimePlace p
local notation "Q" => BaseField p
local notation "ν" => (Valued.v : Valuation Q ℤᵐ⁰)

private theorem norm_valuation (w : FinitePlacesAbove L v₀)
    (he : w.1.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (y : w.1.adicCompletion L) (hy : y ≠ 0) :
    ν (FiniteExtension.localNorm v₀ w.1 y) = (Valued.v y : ℤᵐ⁰) ^
      Module.finrank Q (w.1.adicCompletion L) := by
  obtain ⟨t, ht⟩ := (v₀).valuedAdicCompletion_surjective ℚ (Valued.v y)
  let a := FiniteExtension.completionMap v₀ w.1 t
  have ha : (Valued.v a : ℤᵐ⁰) = Valued.v y := by
    unfold a; rw [FiniteExtension.valuation_completionMap, he, pow_one, ht]
  have ha₀ : a ≠ 0 := by rw [← Valuation.ne_zero_iff Valued.v, ha]; exact (Valuation.ne_zero_iff Valued.v).mpr hy
  let N := FiniteExtension.localNorm v₀ w.1
  have h (x b : w.1.adicCompletion L) (hb : b ≠ 0) (hv : (Valued.v x : ℤᵐ⁰) = Valued.v b) :
      ν (N x) ≤ ν (N b) := by
    have hq : ν (N (x / b)) ≤ 1 := by
      apply FiniteExtension.localNorm_integral v₀ w.1
      change (Valued.v (x / b) : ℤᵐ⁰) ≤ 1
      rw [map_div₀, hv, div_self ((Valuation.ne_zero_iff _).mpr hb)]
    rw [← div_mul_cancel₀ x hb, map_mul, map_mul]
    exact mul_le_of_le_one_left' hq
  have ht' := le_antisymm (h y a ha₀ ha.symm) (h a y hy ha)
  rw [ht']
  unfold N a
  rw [FiniteExtension.localNorm_algebraMap, map_pow, ht]

private theorem norm_of_valuation (w : FinitePlacesAbove L v₀)
    (he : w.1.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (x : ℚˣ) (k : ℤ)
    (hk : -rationalOrder p x = Module.finrank Q (w.1.adicCompletion L) • k) :
    IsRationalTensorNorm L Q x.val := by
  classical
  let d := Module.finrank Q (w.1.adicCompletion L)
  let b := algebraMap ℚ Q x.val
  have hb : b ≠ 0 := (map_ne_zero (algebraMap ℚ Q)).mpr x.ne_zero
  obtain ⟨t, ht⟩ := (v₀).valuedAdicCompletion_surjective ℚ (WithZero.exp k)
  have ht₀ : t ≠ 0 := by rw [← Valuation.ne_zero_iff ν, ht]; exact WithZero.exp_ne_zero
  have hv : ν b = ν (t ^ d) := by
    rw [map_pow, ht, ← WithZero.exp_nsmul, show d • k = WithZero.log (ν b) from by
      simpa only [rationalOrder, neg_neg] using hk.symm, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hb)]
  let u := Units.mk0 (b / t ^ d) (div_ne_zero hb (pow_ne_zero d ht₀))
  have hu : ν u.val = 1 := by
    change ν (b / t ^ d) = 1
    rw [map_div₀, ← hv, div_self ((Valuation.ne_zero_iff _).mpr hb)]
  obtain ⟨c, _, hc⟩ := FiniteExtension.exists_localNorm_eq_of_ramificationIdx_eq_one v₀ w.1 he u hu
  let a := c * Units.map (FiniteExtension.completionMap v₀ w.1).toMonoidHom (Units.mk0 t ht₀)
  have ha : Algebra.norm Q a.val = b := by
    change FiniteExtension.localNorm v₀ w.1 (c.val * FiniteExtension.completionMap v₀ w.1 t) = b
    rw [map_mul, hc, FiniteExtension.localNorm_algebraMap]
    exact div_mul_cancel₀ _ (pow_ne_zero d ht₀)
  let y := Function.update (fun i : FinitePlacesAbove L v₀ => (1 : (i.1.adicCompletion L)ˣ)) w a
  let z : (∀ i : FinitePlacesAbove L v₀, i.1.adicCompletion L)ˣ :=
    ⟨fun i => y i, fun i => (y i).inv, funext fun i => (y i).val_inv, funext fun i => (y i).inv_val⟩
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := L) v₀) ((completedTensorComparison ℚ L).1 v₀)
  refine ⟨Units.map e.symm.toAlgHom.toMonoidHom z, ?_⟩
  change Algebra.norm Q (e.symm z.val) = b
  rw [Algebra.norm_eq_of_algEquiv e.symm, norm_pi, Finset.prod_eq_single_of_mem w (Finset.mem_univ _)]
  · change Algebra.norm Q (y w).val = b
    rw [show y w = a from Function.update_self .., ha]
  · intro i _ hi
    change Algebra.norm Q (y i).val = 1
    simp [y, hi]

variable [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]

/-- Unramified quadratic tensor norms are unrestricted at a split prime and
have precisely even order at an inert prime. -/
theorem isRationalTensorNorm_padic_iff (θ : ℂ →+* PadicAlgCl p) (τ : L →+* ℂ)
    (h : IsUnramifiedAt v₀ L) (x : ℚˣ) :
    IsRationalTensorNorm L ℚ_[p] x.val ↔
      frobeniusPerm L p θ τ = τ ∨ Even (rationalOrder p x) := by
  classical
  have ht : IsRationalTensorNorm L ℚ_[p] x.val ↔ IsRationalTensorNorm L Q x.val :=
    ⟨IsRationalTensorNorm.map L (baseFieldEquiv p).symm.toAlgHom,
      IsRationalTensorNorm.map L (baseFieldEquiv p).toAlgHom⟩
  rw [ht]
  let u := harrisPlace p θ τ
  have hd : Module.finrank Q (u.1.adicCompletion L) =
      if harrisPlace p θ (ComplexEmbedding.conjugate τ) = u then 2 else 1 := by
    rw [localDegree_eq, h u, one_mul]
    exact inertiaDegree_harrisPlace_quadratic θ τ h
  by_cases he : harrisPlace p θ (ComplexEmbedding.conjugate τ) = u
  · rw [ite_eq_left he] at hd
    have hf : frobeniusPerm L p θ τ ≠ τ := by
      intro hf
      have H := inertiaDegree_dvd_of_frobeniusPerm_pow_apply_eq p θ 1 τ (by rwa [pow_one])
      rw [inertiaDegree_harrisPlace_quadratic θ τ h, ite_eq_left he] at H
      norm_num at H
    rw [or_iff_right hf]
    constructor
    · rintro ⟨z, hz⟩
      have hu (w : FinitePlacesAbove L v₀) : w = u := by
        obtain ⟨ψ, rfl⟩ := harrisPlace_surjective p θ w
        rcases eq_or_eq_conjugate_of_quadratic ψ τ with rfl | rfl
        · rfl
        · exact he
      let : Unique (FinitePlacesAbove L v₀) := ⟨⟨u⟩, hu⟩
      let e := AlgEquiv.ofBijective (finiteTensorMap (L := L) v₀) ((completedTensorComparison ℚ L).1 v₀)
      rw [← Algebra.norm_eq_of_algEquiv e, norm_pi, Finset.univ_unique, Finset.prod_singleton] at hz
      let y := e z.val u
      have hy : y ≠ 0 := by
        have h₁ : FiniteExtension.localNorm v₀ u.1 y = algebraMap ℚ Q x.val := hz
        intro h₀
        change Algebra.norm Q y = _ at h₁
        rw [h₀, Algebra.norm_zero] at h₁
        exact (map_ne_zero (algebraMap ℚ Q)).mpr x.ne_zero h₁.symm
      have hv := norm_valuation u (h u) y hy
      rw [hd, show FiniteExtension.localNorm v₀ u.1 y = algebraMap ℚ Q x.val from hz] at hv
      unfold rationalOrder
      rw [hv, WithZero.log_pow, two_smul, neg_add]
      exact ⟨_, rfl⟩
    · rintro ⟨k, hk⟩
      exact norm_of_valuation u (h u) x (-k) (by rw [hd, two_smul, hk, neg_add])
  · rw [ite_eq_right he] at hd
    have hf : frobeniusPerm L p θ τ = τ := by
      refine (eq_or_eq_conjugate_of_quadratic _ τ).resolve_right fun hh => he ?_
      rw [← hh]
      exact harrisPlace_frobeniusPerm p θ τ
    exact iff_of_true (norm_of_valuation u (h u) x (-rationalOrder p x) (by rw [hd, one_smul]))
      (.inl hf)

end Langlands.Shimura.PEL.KottwitzPointCount
