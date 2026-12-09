import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumann
import Langlands.Group.GL.PermutationInversionCancellation

/-! # The cocycle of completed root factors for Kazhdan–Patterson intertwining -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear NumberField
open scoped commutatorElement _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

section Roots

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D

/-- Opposite roots give inverse Hecke characters if commutators of lifts along the coroot
are killed by the exponent in the power correction. -/
theorem IsKPRootPowerHeckeCharacter.swap_of_commutator
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {i j : Fin r} {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ)
    (hcomm : ∀ (m m' : E) (x y : Ideles K), P m = kpCorootMatrix i j x →
      P m' = kpCorootMatrix i j y → ⁅m, m'⁆ ^ (n * (n - 1) / 2) = 1) :
    IsKPRootPowerHeckeCharacter D c ω j i χ⁻¹ := by
  intro x m b hm hb hbmem
  change P m = kpCorootMatrix j i x at hm
  change P b = kpSignMatrix K j at hb
  obtain ⟨a, ha⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have hm' : P m = kpCorootMatrix i j x⁻¹ := by
    simpa only [kpCorootMatrix, MonoidHom.comp_apply, kpCorootTuple_apply, inv_inv,
      mul_comm (Pi.mulSingle j x : Fin r → Ideles K) (Pi.mulSingle i x⁻¹)] using hm
  have hab : P (a⁻¹ * b) = kpCorootMatrix i j (-1) := by
    rw [map_mul, map_inv, ha, hb, kpSignMatrix, kpSignMatrix, kpCorootMatrix, MonoidHom.comp_apply,
      kpCorootTuple_apply, ← map_inv, ← map_mul, ← Pi.mulSingle_inv]
    simp
  have hcentral : ⁅m, a⁻¹ * b⁆ ∈ Subgroup.center E :=
    commutatorElement_mem_center_of_diagonal D hm' hab
  have hcomm' := Subgroup.mem_center_iff.mp hcentral
  have hmul : Commute ⁅m, a⁆ ⁅m, a⁻¹ * b⁆ := hcomm' _
  have hpower : ⁅m, b⁆ ^ (n * (n - 1) / 2) = ⁅m, a⁆ ^ (n * (n - 1) / 2) := by
    conv_lhs => rw [show b = a * (a⁻¹ * b) from (mul_inv_cancel_left a b).symm]
    rw [commutatorElement_mul_right_of_commute (hcomm' a).symm,
      hmul.mul_pow, hcomm m (a⁻¹ * b) x⁻¹ (-1) hm' hab, mul_one]
  have hamem := rootPower_mem_kpPowerCenterPreimage D c i j x⁻¹ m a hm' ha
  change (χ.onIdeles x)⁻¹ = ω ⟨m ^ n * ⁅m, b⁆ ^ (n * (n - 1) / 2), hbmem⟩
  rw [← map_inv χ.onIdeles, hχ x⁻¹ m a hm' ha hamem]
  exact congrArg ω (Subtype.ext (congrArg (fun z : E => m ^ n * z) hpower.symm))

/-- A system of Hecke characters and completed functions can be chosen on all ordered
roots, with the opposite character equal to the inverse character. -/
theorem exists_kpIntertwiningNormalizationFactors
    {ω : kpPowerCenterPreimage D c →* ℂˣ}
    (hA : ∀ a : A, a ^ n = 1)
    (hroot : ∀ i j : Fin r, i ≠ j → ∃ χ : HeckeCharacter K,
      IsKPRootPowerHeckeCharacter D c ω i j χ)
    (hcomm : ∀ i j : Fin r, i ≠ j → ∀ (m m' : E) (x y : Ideles K),
      P m = kpCorootMatrix i j x → P m' = kpCorootMatrix i j y →
        ⁅m, m'⁆ ^ (n * (n - 1) / 2) = 1) :
    ∃ (χ : Fin r → Fin r → HeckeCharacter K) (Λ : Fin r → Fin r → ℂ → ℂ),
      (∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) ∧
      (∀ i j, i ≠ j → χ j i = (χ i j)⁻¹) ∧
      (∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j)) := by
  have h : ∀ i j : Fin r, ∃ χ : HeckeCharacter K,
      i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j χ := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, fun h => (h hij).elim⟩
    · obtain ⟨χ, hχ⟩ := hroot i j hij
      exact ⟨χ, fun _ => hχ⟩
  choose χ hχ using h
  choose Λ hΛ using fun i j => HeckeCharacter.exists_isCompletedLFunction (χ i j)
  refine ⟨χ, Λ, hχ, ?_, fun i j _ => hΛ i j⟩
  intro i j hij
  apply HeckeCharacter.ext_onIdeles
  intro x
  rw [(hχ j i hij.symm).onIdeles_eq D c hA,
    ((hχ i j hij).swap_of_commutator (hcomm i j hij)).onIdeles_eq D c hA]

/-- Transport the chosen root characters to a Weyl-conjugate inducing character. -/
theorem isKPRootPowerHeckeCharacter_weyl_pullback {σ : RationalGL K r →* E}
    (hσ : ∀ γ, P (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (b : Equiv.Perm (Fin r)) {i j : Fin r} (hij : i ≠ j) :
    IsKPRootPowerHeckeCharacter D c (kpEisensteinWeylCharacter D c σ hσ b ω)
      i j (χ (b⁻¹ i) (b⁻¹ j)) := by
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
    (hχ (b⁻¹ i) (b⁻¹ j) ((b⁻¹).injective.ne hij)).weyl hσ b

end Roots

section Scalars

variable {r : ℕ}

/-- All the ordered-root completed values are analytic and nonzero at this parameter. -/
def IsKPIntertwiningNormalizationRegular (n : ℕ) (Λ : Fin r → Fin r → ℂ → ℂ)
    (ν : Fin r → ℂ) : Prop :=
  ∀ i j, i ≠ j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j)) ∧
    Λ i j (1 + n * (ν i - ν j)) ≠ 0

/-- The scalar multiplying the convergent integral to obtain the normalized operator.
The completed function for the opposite root represents the inverse Hecke character. -/
def kpIntertwiningNormalizationFactor (n : ℕ) (Λ : Fin r → Fin r → ℂ → ℂ)
    (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ) : ℂ :=
  ∏ p ∈ permutationInversions r w,
    Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) / Λ p.2 p.1 (1 + n * (ν p.2 - ν p.1))

/-- In the normalization equation the denominator uses the dual completed function
at `1 - n(νᵢ - νⱼ)`. -/
theorem kpIntertwiningNormalizationFactor_eq_div (n : ℕ) (Λ : Fin r → Fin r → ℂ → ℂ)
    (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ) :
    kpIntertwiningNormalizationFactor n Λ w ν =
      (∏ p ∈ permutationInversions r w, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) /
        (∏ p ∈ permutationInversions r w, Λ p.2 p.1 (1 - n * (ν p.1 - ν p.2))) := by
  rw [kpIntertwiningNormalizationFactor, Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  congr 1
  ring

/-- At simultaneous regular values, inversion products for `a * b` factor into the
product for `b` and the product for `a` on the `b`-transported data. -/
def KPIntertwiningNormalizationScalarCocycle (n : ℕ) (Λ : Fin r → Fin r → ℂ → ℂ) : Prop :=
  ∀ (a b : Equiv.Perm (Fin r)) (ν : Fin r → ℂ),
    IsKPIntertwiningNormalizationRegular n Λ ν →
    kpIntertwiningNormalizationFactor n Λ (a * b) ν =
      kpIntertwiningNormalizationFactor n Λ b ν *
        kpIntertwiningNormalizationFactor n (fun i j => Λ (b⁻¹ i) (b⁻¹ j)) a (fun i => ν (b⁻¹ i))

theorem kpIntertwiningNormalizationScalarCocycle (n : ℕ) (Λ : Fin r → Fin r → ℂ → ℂ) :
    KPIntertwiningNormalizationScalarCocycle n Λ := by
  intro a b ν hν
  let g (p : Fin r × Fin r) :=
    Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) / Λ p.2 p.1 (1 + n * (ν p.2 - ν p.1))
  have hg (i j : Fin r) (hij : i < j) : g (i, j) * g (j, i) = 1 := by
    dsimp only [g, Prod.fst, Prod.snd]
    field_simp [(hν i j hij.ne).2, (hν j i hij.ne.symm).2]
  have h := prod_permutationInversions_mul_of_cancelled_pairs a b g
    (fun i j hij _ _ => hg i j hij)
  exact h

theorem isOpen_kpIntertwiningNormalizationRegular (n : ℕ) (Λ : Fin r → Fin r → ℂ → ℂ) :
    IsOpen {ν | IsKPIntertwiningNormalizationRegular n Λ ν} := by
  refine isOpen_iff_mem_nhds.mpr fun ν hν => ?_
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
  · obtain ⟨han, hne⟩ := hν i j hij
    let s (η : Fin r → ℂ) := (1 : ℂ) + n * (η i - η j)
    have hs : Continuous s := by dsimp [s]; fun_prop
    have hcont : ContinuousAt (fun η => Λ i j (s η)) ν :=
      han.continuousAt.comp' (f := s) hs.continuousAt
    filter_upwards [(hs.tendsto ν).eventually han.eventually_analyticAt, hcont.eventually_ne hne]
      with η hanη hneη _
    exact ⟨hanη, hneη⟩

/-- Completed root values are simultaneously analytic and nonzero on a dense set.
On the line in direction `k ↦ k`, every ordered root has nonzero slope. -/
theorem dense_kpIntertwiningNormalizationRegular {K : Type u} [Field K] [NumberField K]
    (n : ℕ) [NeZero n] {χ : Fin r → Fin r → HeckeCharacter K}
    {Λ : Fin r → Fin r → ℂ → ℂ}
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j)) :
    Dense {ν | IsKPIntertwiningNormalizationRegular n Λ ν} := by
  intro ν
  let v := NormalizedConstantTerm.genericDirection r
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsKPIntertwiningNormalizationRegular n Λ (ν + t • v) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · exact (NormalizedConstantTerm.eventually_root_line n (i, j) ν v
        (NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n) hij) 1
        (hΛ i j hij).1 (hΛ i j hij).not_eventually_eq_zero).mono fun _ h _ => h
  have ht : Tendsto (fun t : ℂ => ν + t • v) (𝓝[≠] 0) (𝓝 ν) := by
    have h : Tendsto (fun t : ℂ => ν + t • v) (𝓝 0) (𝓝 (ν + (0 : ℂ) • v)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht hev

end Scalars

end Langlands.KazhdanPatterson
