import Langlands.Analysis.Meromorphic.KernelInvariantLineRestriction
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletHolomorphy
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # The norm line and the distinguished root character -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open Langlands.Analysis.Meromorphic Langlands.Global
open scoped Manifold NNReal NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The parameter of the positive root of `GL₂`. -/
def kpRankTwoRootGap : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) -
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)

/-- The root-power character corresponding to the extension `χ` of a Gauss
series character. It is the inverse extension times the norm to power `-n`. -/
def kpGaussRootCharacter (n : ℕ) (χ : HeckeCharacter K) : HeckeCharacter K :=
  χ⁻¹ * HeckeCharacter.normPower K (-(n : ℂ))

theorem kpGaussRootCharacter_twist (χ : HeckeCharacter K) (s : ℂ) :
    kpGaussRootCharacter n (χ * HeckeCharacter.normPower K (-(n : ℂ) * s)) =
      kpGaussRootCharacter n χ * HeckeCharacter.normPower K ((n : ℂ) * s) := by
  have hInv : (HeckeCharacter.normPower K (-(n : ℂ) * s))⁻¹ =
      HeckeCharacter.normPower K ((n : ℂ) * s) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← HeckeCharacter.normPower_add, neg_mul, neg_add_cancel, HeckeCharacter.normPower_zero]
  apply ContinuousMonoidHom.ext
  intro x
  have hInvx := congrArg (fun ξ : HeckeCharacter K => ξ x) hInv
  change (HeckeCharacter.normPower K (-(n : ℂ) * s) x)⁻¹ =
    HeckeCharacter.normPower K ((n : ℂ) * s) x at hInvx
  change (χ x * HeckeCharacter.normPower K (-(n : ℂ) * s) x)⁻¹ *
      HeckeCharacter.normPower K (-(n : ℂ)) x =
    (χ x)⁻¹ * HeckeCharacter.normPower K (-(n : ℂ)) x *
      HeckeCharacter.normPower K ((n : ℂ) * s) x
  rw [mul_inv_rev, hInvx]
  ac_rfl

/-- The root hyperplane condition on ideles is equality of the shifted root
character with the idele norm. -/
theorem kpGaussRootCharacter_twist_eq_norm_iff (χ : HeckeCharacter K) (s : ℂ) :
    kpGaussRootCharacter n χ * HeckeCharacter.normPower K ((n : ℂ) * s) =
        HeckeCharacter.normPower K 1 ↔
      ∀ x : Ideles K, ((kpGaussRootCharacter n χ).onIdeles x : ℂ) *
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * s) =
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) := by
  have he (x : Ideles K) :
      ((kpGaussRootCharacter n χ * HeckeCharacter.normPower K ((n : ℂ) * s)).onIdeles x : ℂ) =
        ((kpGaussRootCharacter n χ).onIdeles x : ℂ) *
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * s) := by
    change (↑((kpGaussRootCharacter n χ).onIdeles x *
      (HeckeCharacter.normPower K ((n : ℂ) * s)).onIdeles x) : ℂ) = _
    rw [Units.val_mul, HeckeCharacter.normPower_onIdeles]
  constructor
  · intro h x
    rw [← he, h, HeckeCharacter.normPower_onIdeles, Complex.cpow_one]
  · intro h
    apply HeckeCharacter.ext_onIdeles
    intro x
    rw [he, h x, HeckeCharacter.normPower_onIdeles, Complex.cpow_one]

variable [NeZero n]

/-- On the root hyperplane the norm-twisted Gauss character is the character
of exponent `1 + 1/n`. -/
theorem kpGauss_poleCharacter_of_rootNorm
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {s : ℂ}
    (h : kpGaussRootCharacter n χ * HeckeCharacter.normPower K ((n : ℂ) * s) =
      HeckeCharacter.normPower K 1) (a : KPGaussLocalPowerGroup K S n) :
    (φ.localCharacter a : ℂ) * kpGaussLocalNormTwist a s =
      kpGaussLocalNormTwist a (1 + 1 / (n : ℂ)) := by
  apply hχ.poleCharacter_of_normTwist _ a
  rw [← kpGaussRootCharacter_twist] at h
  let χs := χ * HeckeCharacter.normPower K (-(n : ℂ) * s)
  change χs⁻¹ * HeckeCharacter.normPower K (-(n : ℂ)) = HeckeCharacter.normPower K 1 at h
  have hinv : (HeckeCharacter.normPower K 1)⁻¹ = HeckeCharacter.normPower K (-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← HeckeCharacter.normPower_add, add_neg_cancel, HeckeCharacter.normPower_zero]
  calc
    χs = HeckeCharacter.normPower K (-(n : ℂ)) *
        (χs⁻¹ * HeckeCharacter.normPower K (-(n : ℂ)))⁻¹ := by
      apply ContinuousMonoidHom.ext
      intro x
      change χs x = HeckeCharacter.normPower K (-(n : ℂ)) x *
        ((χs x)⁻¹ * HeckeCharacter.normPower K (-(n : ℂ)) x)⁻¹
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = HeckeCharacter.normPower K (-(n : ℂ) - 1) := by
      rw [h, hinv, ← HeckeCharacter.normPower_add, sub_eq_add_neg]

variable [NumberField.IsTotallyComplex K] [IsPrincipalIdealRing R[K, S]]

/-- Comparison with a meromorphic function of the two inducing parameters
gives the one-variable continuation. The comparison uses the normalized
function on the convergence chamber and near each point of interest. -/
theorem exists_kpGaussNormLineContinuation_of_comparison
    (hζ : (primitiveRoots n K).Nonempty)
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ψ : AddChar (Adeles K) Circle) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (X : R[K, S]) (hX : X ≠ 0) {φ : KPGaussSeriesCharacter K S n} {σ : ℝ}
    (hφ : φ.HasAbsoluteExponent σ) (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ})
    {Φ : (Fin 2 → ℂ) → ℂ} {V : Set (Fin 2 → ℂ)}
    (hΦ : IsMeromorphicOn 𝓘(ℂ, Fin 2 → ℂ) Φ V)
    (hcompare : ∀ ν ∈ V, (3 : ℝ) / 2 < σ + (kpRankTwoRootGap ν).re →
      Φ ν = kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ (kpRankTwoRootGap ν))
    (hregular : ∀ ν, 1 < σ + (kpRankTwoRootGap ν).re →
      kpGaussRootCharacter n χ.val * HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν) ≠
        HeckeCharacter.normPower K 1 →
      ∃ W ∈ 𝓝 ν, ∃ h : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ h W ∧ EqOn Φ h (W ∩ V))
    (hbound : ∀ ν, 1 < σ + (kpRankTwoRootGap ν).re →
      kpGaussRootCharacter n χ.val * HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν) =
        HeckeCharacter.normPower K 1 →
      ∃ C : ℝ, ∀ᶠ x in 𝓝[V] ν, ‖(kpRankTwoRootGap x - kpRankTwoRootGap ν) * Φ x‖ ≤ C) :
    ∃ F : ℂ → ℂ, MeromorphicNFOn F univ ∧
      (∀ s, (3 : ℝ) / 2 < σ + s.re → F s = kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ s) ∧
      ∀ s, 1 < σ + s.re →
        (-1 : WithTop ℤ) ≤ meromorphicOrderAt F s ∧
        (meromorphicOrderAt F s < 0 →
          ∀ a : KPGaussLocalPowerGroup K S n,
            (φ.localCharacter a : ℂ) * kpGaussLocalNormTwist a s =
              kpGaussLocalNormTwist a (1 + 1 / (n : ℂ))) := by
  classical
  let v : Fin 2 → ℂ := Pi.single 0 1
  have hv : kpRankTwoRootGap v = 1 := by simp [v, kpRankTwoRootGap]
  have hline (z : ℂ) : kpRankTwoRootGap (z • v) = z := by
    rw [map_smul, hv, smul_eq_mul, mul_one]
  let O := {ν : Fin 2 → ℂ | (3 : ℝ) / 2 < σ + (kpRankTwoRootGap ν).re}
  have hO : IsOpen O := isOpen_lt continuous_const
    (continuous_const.add
      (Complex.continuous_re.comp kpRankTwoRootGap.toContinuousLinearMap.continuous))
  have hOne : O.Nonempty := by
    refine ⟨((2 - σ : ℝ) : ℂ) • v, ?_⟩
    change (3 : ℝ) / 2 < σ + (kpRankTwoRootGap (((2 - σ : ℝ) : ℂ) • v)).re
    rw [hline, Complex.ofReal_re]
    linarith
  have hmer : Meromorphic (regularizedLineRestriction Φ V v) := by
    refine meromorphic_regularizedLineRestriction_of_kernel_invariant_on_open hΦ
      kpRankTwoRootGap (hv.trans_ne one_ne_zero) ?_
    intro u hu
    refine ⟨O, hO, hOne, fun x hx hxV hxuV => ?_⟩
    have hgap : kpRankTwoRootGap (x + u) = kpRankTwoRootGap x := by rw [map_add, hu, add_zero]
    rw [hcompare (x + u) hxuV (by rw [hgap]; exact hx), hcompare x hxV hx, hgap]
  let F := normalFormLineRestriction Φ V v
  refine ⟨F, normalFormLineRestriction_meromorphicNFOn, ?_, ?_⟩
  · intro s hs
    let g := kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ
    have hg : DifferentiableOn ℂ (fun ν => g (kpRankTwoRootGap ν)) O := by
      intro ν hν
      exact ((analyticAt_kpGaussDirichletSeriesNormTwist hζ htame ε hε ψ hψ X hX hφ T χ hν
        ).differentiableAt.comp ν
          kpRankTwoRootGap.toContinuousLinearMap.differentiableAt).differentiableWithinAt
    have hsO : s • v ∈ O := by
      change (3 : ℝ) / 2 < σ + (kpRankTwoRootGap (s • v)).re
      rwa [hline]
    have he := (analyticAt_normalFormLineRestriction_of_local_eqOn hΦ.2.1 hmer
      hO hsO hg (fun x hx => hcompare x hx.2 hx.1)).2
    simpa only [hline] using he
  · intro s hs
    have hs' : 1 < σ + (kpRankTwoRootGap (s • v)).re := by rwa [hline]
    by_cases hr : kpGaussRootCharacter n χ.val * HeckeCharacter.normPower K ((n : ℂ) * s) =
        HeckeCharacter.normPower K 1
    · obtain ⟨C, hC⟩ := hbound (s • v) hs' (by rwa [hline])
      have hB : ∃ C : ℝ, ∀ᶠ x in 𝓝[V] (s • v), ‖kpRankTwoRootGap (x - s • v) * Φ x‖ ≤ C :=
        ⟨C, hC.mono fun x hx => by rwa [map_sub]⟩
      exact ⟨meromorphicOrderAt_normalFormLineRestriction_ge_neg_one_of_bounded
        hΦ.1 hΦ.2.1 (differentiableOn_of_isHolomorphicOn hΦ.2.2.1) hmer
        kpRankTwoRootGap (hv.trans_ne one_ne_zero) hB,
        fun _ => kpGauss_poleCharacter_of_rootNorm χ.property hr⟩
    · obtain ⟨W, hW, h, hh, he⟩ := hregular (s • v) hs' (by rwa [hline])
      obtain ⟨U, hUW, hU, hsU⟩ := mem_nhds_iff.mp hW
      have ha := (analyticAt_normalFormLineRestriction_of_local_eqOn hΦ.2.1 hmer
        hU hsU (hh.mono hUW) (fun x hx => he ⟨hUW hx.1, hx.2⟩)).1
      have horder : (-1 : WithTop ℤ) ≤ 0 := by
        change (↑(-1 : ℤ) : WithTop ℤ) ≤ ↑(0 : ℤ)
        exact WithTop.coe_le_coe.mpr (by decide)
      exact ⟨horder.trans ha.meromorphicOrderAt_nonneg,
        fun hneg => (not_lt_of_ge ha.meromorphicOrderAt_nonneg hneg).elim⟩

end Langlands.KazhdanPatterson
