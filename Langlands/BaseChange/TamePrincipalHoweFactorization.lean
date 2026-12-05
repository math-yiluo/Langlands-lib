import Langlands.BaseChange.TameHoweFactorization
import Langlands.BushnellKutzko.PureStratumApproximationBoundedApproximation

/-! # Howe factorization of principal units in tame extensions

Let `F` be a non-archimedean local field and `K/F` a finite extension whose ramification index
is invertible in `𝒪_F`. Every `γ ∈ 𝔬_K` with `γ ≡ 1` modulo `𝔭_K` and `γ ∉ F` factors as
`γ = η (1 + δ γ')`, where `η ∈ 𝒪_F` satisfies `η ≡ 1` modulo `𝔭_F`, `γ'` is a principal unit
of `𝔬_K`, and `δ ∉ F` is minimal over `F` as a generator of `F(δ)`. This is the factorization
of Waldspurger VII 4 (*Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canad. J. Math. 43 (1991), printed p. 889).

The proof chooses `η ∈ 𝒪_F` with `γ - η` divisible by the largest possible power `ϖ^k` of a
prime element of `𝔬_K`. Such a largest power exists because elements of `F` cannot approximate
`γ ∉ F` arbitrarily well: an `F`-linear functional `l` with `l 1 = 1` has a common denominator
on `𝔬_K` (the Library's `exists_common_denominator`). The factorization of
`Langlands.BaseChange.TameHoweFactorization` applied to `γ / η - 1` gives `δ` and `γ'`. If `δ`
were in `F`, then `η (1 + δ)` would approximate `γ` modulo `ϖ^{k+1}`. -/

noncomputable section

open ValuativeRel IsLocalRing Langlands.BushnellKutzko IntermediateField

namespace Langlands.BaseChange.TamePrincipalHoweFactorization

open Langlands.BaseChange.TameHoweFactorization

universe uF uE

section Approximation

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {K : Type uE} [Field K] [Algebra F K] [FiniteDimensional F K]

local notation "𝒪ₖ" => subfieldIntegers F K

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] in
/-- An `F`-linear functional on `K` with value `1` at `1`. -/
theorem exists_linearMap_apply_one : ∃ l : K →ₗ[F] F, l 1 = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F K, φ 1 ≠ 0 :=
    not_forall.mp ((Module.forall_dual_apply_eq_zero_iff F (1 : K)).not.mpr one_ne_zero)
  exact ⟨(φ 1)⁻¹ • φ, by simp [hφ]⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F K] in
/-- The image of `x ∈ 𝒪_F` in `𝔬_K`, viewed in `K`. -/
theorem coe_algebraMap_integers (x : 𝒪[F]) :
    ((algebraMap 𝒪[F] 𝒪ₖ x : 𝒪ₖ) : K) = algebraMap F K (x : F) := by
  rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply 𝒪[F] F K]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F K] in
/-- An element of `F` whose image in `K` is integral over `𝒪_F` lies in `𝒪_F`. -/
theorem exists_eq_of_algebraMap_mem {c : F} (hc : algebraMap F K c ∈ 𝒪ₖ) :
    ∃ c' : 𝒪[F], (c' : F) = c := by
  have h1 : IsIntegral 𝒪[F] (algebraMap F K c) := hc
  have hinj : Function.Injective ((Algebra.ofId F K).restrictScalars 𝒪[F]) :=
    (algebraMap F K).injective
  have h2 : IsIntegral 𝒪[F] c := (isIntegral_algHom_iff _ hinj).mp h1
  exact ⟨⟨c, (Valuation.integer.integers (valuation F)).mem_of_integral h2⟩, rfl⟩

/-- **Bounded approximation by `F`.** If `γ ∈ 𝔬_K` does not lie in `F`, a fixed power of a prime
element `ϖ` of `𝔬_K` divides no difference `γ - x` with `x ∈ 𝒪_F`. -/
theorem exists_not_pow_dvd_sub {ϖ : 𝒪ₖ} (hϖ : Irreducible ϖ) {γ : 𝒪ₖ}
    (hγ : (γ : K) ∉ Set.range (algebraMap F K)) :
    ∃ B : ℕ, ∀ x : 𝒪[F], ¬ ϖ ^ B ∣ γ - algebraMap 𝒪[F] 𝒪ₖ x := by
  classical
  have := subfieldIntegers_isDiscreteValuationRing F K
  obtain ⟨l, hl⟩ := exists_linearMap_apply_one (F := F) (K := K)
  have hlF : ∀ c : F, l (algebraMap F K c) = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hl, smul_eq_mul, mul_one]
  obtain ⟨s, hs0, hs⟩ :=
    PureApproximation.exists_common_denominator (E := K) (fun _ : Unit => l)
  have hsF : (s : F) ≠ 0 := fun h => hs0 (Subtype.ext h)
  obtain ⟨πF, hπF⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨v, hv⟩ := baseUniformizer_factorization F K hπF hϖ
  -- the fixed nonzero element `a = s γ - s l(γ)` of `𝔬_K`
  let t : 𝒪[F] := ⟨(s : F) * l γ, hs γ γ.2 ()⟩
  let a : 𝒪ₖ := algebraMap 𝒪[F] 𝒪ₖ s * γ - algebraMap 𝒪[F] 𝒪ₖ t
  have haK : (a : K) = algebraMap F K (s : F) * ((γ : K) - algebraMap F K (l γ)) := by
    simp only [a, t, Subalgebra.coe_sub, Subalgebra.coe_mul, coe_algebraMap_integers, map_mul]
    ring
  have ha0 : a ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝒪ₖ => (z : K)) h
    simp only [haK, ZeroMemClass.coe_zero, mul_eq_zero, map_eq_zero, hsF, false_or,
      sub_eq_zero] at h'
    exact hγ ⟨l γ, h'.symm⟩
  have hπK : ¬ IsUnit (algebraMap 𝒪[F] 𝒪ₖ πF) := by
    have := subfieldIntegers_isLocalHom F K
    exact fun h => hπF.not_isUnit ((isUnit_map_iff _ _).mp h)
  obtain ⟨N, hN⟩ := FiniteMultiplicity.of_not_isUnit hπK ha0
  refine ⟨subfieldRamificationIndex F K * (N + 1), fun x hx => hN ?_⟩
  obtain ⟨w, hw⟩ := hx
  -- `γ - x = π_F ^ (N + 1) w'`
  set w' : 𝒪ₖ := ((v⁻¹ : 𝒪ₖˣ) : 𝒪ₖ) ^ (N + 1) * w with hw'_def
  have hw' : γ - algebraMap 𝒪[F] 𝒪ₖ x = algebraMap 𝒪[F] 𝒪ₖ πF ^ (N + 1) * w' := by
    rw [hw, hv, hw'_def, pow_mul, mul_pow, mul_mul_mul_comm, ← mul_pow, Units.mul_inv, one_pow,
      one_mul]
  have hw'K : (γ : K) - algebraMap F K (x : F) = algebraMap F K (πF : F) ^ (N + 1) * (w' : K) := by
    have h := congrArg (fun z : 𝒪ₖ => (z : K)) hw'
    simpa only [Subalgebra.coe_sub, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      coe_algebraMap_integers] using h
  -- apply `l`
  have hlw : l γ - (x : F) = (πF : F) ^ (N + 1) * l w' := by
    have h := congrArg l hw'K
    rwa [map_sub, hlF, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul] at h
  let r : 𝒪[F] := ⟨(s : F) * l w', hs w' w'.2 ()⟩
  refine ⟨algebraMap 𝒪[F] 𝒪ₖ s * w' - algebraMap 𝒪[F] 𝒪ₖ r, Subtype.ext ?_⟩
  simp only [haK, r, Subalgebra.coe_mul, Subalgebra.coe_sub, SubmonoidClass.coe_pow,
    coe_algebraMap_integers, map_mul]
  have hγK : (γ : K) = algebraMap F K (x : F) + algebraMap F K (πF : F) ^ (N + 1) * (w' : K) := by
    rw [← hw'K]
    ring
  have hlγ : l γ = (x : F) + (πF : F) ^ (N + 1) * l w' := by
    rw [← hlw]
    ring
  rw [hlγ, map_add, map_mul, map_pow, hγK]
  ring

/-- **Best approximation by `𝒪_F`.** If `γ ∈ 𝔬_K` with `ϖ ∣ γ - 1` does not lie in `F`, there are
`k ≥ 1` and `η ∈ 𝒪_F` with `ϖ^k ∣ γ - η` such that `ϖ^{k+1}` divides no difference `γ - x`
with `x ∈ 𝒪_F`. -/
theorem exists_best_approximation {ϖ : 𝒪ₖ} (hϖ : Irreducible ϖ) {γ : 𝒪ₖ}
    (hγ1 : ϖ ∣ γ - 1) (hγ : (γ : K) ∉ Set.range (algebraMap F K)) :
    ∃ (k : ℕ) (η : 𝒪[F]), 1 ≤ k ∧ ϖ ^ k ∣ γ - algebraMap 𝒪[F] 𝒪ₖ η ∧
      ∀ x : 𝒪[F], ¬ ϖ ^ (k + 1) ∣ γ - algebraMap 𝒪[F] 𝒪ₖ x := by
  classical
  obtain ⟨B, hB⟩ := exists_not_pow_dvd_sub hϖ hγ
  let P : ℕ → Prop := fun k => ∃ x : 𝒪[F], ϖ ^ k ∣ γ - algebraMap 𝒪[F] 𝒪ₖ x
  have hP1 : P 1 := ⟨1, by simpa using hγ1⟩
  have hB1 : 1 ≤ B := by
    by_contra h
    have hB0 : B = 0 := by omega
    exact hB 0 (by simp [hB0])
  obtain ⟨η, hη⟩ : P (Nat.findGreatest P B) := Nat.findGreatest_spec hB1 hP1
  refine ⟨Nat.findGreatest P B, η, Nat.le_findGreatest hB1 hP1, hη, fun x hx => ?_⟩
  by_cases hkB : Nat.findGreatest P B + 1 ≤ B
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hkB ⟨x, hx⟩
  · exact hB x ((pow_dvd_pow ϖ (by omega)).trans hx)

end Approximation

section Factorization

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {K : Type uE} [Field K] [Algebra F K] [FiniteDimensional F K]

local notation "𝒪ₖ" => subfieldIntegers F K

/-- **Howe factorization of principal units in a tame extension** (Waldspurger VII 4). If the
ramification index of `K/F` is invertible in `𝒪_F`, every `γ ∈ 𝔬_K` with `γ ≡ 1` modulo `𝔭_K`
and `γ ∉ F` factors as `γ = η (1 + δ γ')`, where `η ∈ 𝒪_F` with `η ≡ 1` modulo `𝔭_F`, `γ'` is
a principal unit of `𝔬_K`, `δ ∉ F`, and `δ` is minimal over `F` as a generator of `F(δ)`. -/
theorem exists_principalHoweFactorization
    (htame : IsUnit ((subfieldRamificationIndex F K : ℕ) : 𝒪[F])) {γ : 𝒪ₖ}
    (hγ1 : γ - 1 ∈ subfieldMaximalIdeal F K) (hγ : (γ : K) ∉ Set.range (algebraMap F K)) :
    ∃ (η : 𝒪[F]) (δ γ' : Kˣ), η - 1 ∈ 𝓂[F] ∧
      (γ : K) = algebraMap F K (η : F) * (1 + δ * γ') ∧
      (∃ y : 𝒪ₖ, (y : K) = γ' ∧ y - 1 ∈ subfieldMaximalIdeal F K) ∧
      F⟮(δ : K)⟯ ≠ ⊥ ∧ IsMinimalOver F F⟮(δ : K)⟯ (AdjoinSimple.gen F (δ : K)) := by
  classical
  have := subfieldIntegers_isDiscreteValuationRing F K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪ₖ
  have hdvd_iff : ∀ z : 𝒪ₖ, z ∈ subfieldMaximalIdeal F K ↔ ϖ ∣ z := fun z => by
    rw [subfieldMaximalIdeal_eq, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  obtain ⟨k, η, hk1, hη, hbest⟩ := exists_best_approximation hϖ ((hdvd_iff _).mp hγ1) hγ
  -- `η ≡ 1` modulo `𝔭_F`
  have hη1 : η - 1 ∈ 𝓂[F] := by
    have h1 : ϖ ∣ algebraMap 𝒪[F] 𝒪ₖ (η - 1) := by
      have h : algebraMap 𝒪[F] 𝒪ₖ (η - 1) = (γ - 1) - (γ - algebraMap 𝒪[F] 𝒪ₖ η) := by
        rw [map_sub, map_one]
        ring
      rw [h]
      exact dvd_sub ((hdvd_iff _).mp hγ1) ((dvd_pow_self ϖ (by omega)).trans hη)
    have h2 : algebraMap 𝒪[F] 𝒪ₖ (η - 1) ∈ maximalIdeal 𝒪ₖ := by
      rw [← subfieldMaximalIdeal_eq, hdvd_iff]
      exact h1
    rw [mem_maximalIdeal, mem_nonunits_iff] at h2 ⊢
    exact fun hu => h2 (hu.map _)
  have hηu : IsUnit η :=
    Langlands.Geometry.Building.isUnit_of_sub_one_mem_maximalIdeal hη1
  have hηF : (η : F) ≠ 0 := fun h => hηu.ne_zero (Subtype.ext h)
  have hηK : algebraMap F K (η : F) ≠ 0 := (_root_.map_ne_zero _).mpr hηF
  -- `β = γ / η - 1`
  have hβ0 : (γ : K) / algebraMap F K (η : F) - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero, div_eq_one_iff_eq hηK] at h
    exact hγ ⟨η, h.symm⟩
  obtain ⟨δ, γ', hβ, ⟨y, hy, hy1⟩, hmin⟩ := exists_howeFactorization htame (Units.mk0 _ hβ0)
  have hβK : (γ : K) / algebraMap F K (η : F) - 1 = (δ : K) * (γ' : K) := by
    have h := congrArg (fun z : Kˣ => (z : K)) hβ
    simpa using h
  have hγK : (γ : K) = algebraMap F K (η : F) * (1 + (δ : K) * (y : K)) := by
    rw [hy, ← hβK]
    field_simp
    ring
  refine ⟨η, δ, γ', hη1, by rw [← hy]; exact hγK, ⟨y, hy, hy1⟩, ?_, hmin⟩
  -- `δ ∉ F`
  intro hbot
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (adjoin_simple_eq_bot_iff.mp hbot)
  have hyu : IsUnit y := Langlands.Geometry.Building.isUnit_of_sub_one_mem_maximalIdeal
    (by rw [← subfieldMaximalIdeal_eq]; exact hy1)
  have hy0 : (y : K) ≠ 0 := fun h => hyu.ne_zero (Subtype.ext h)
  -- `c = (γ - η) η⁻¹ y⁻¹` lies in `𝔬_K`, hence in `𝒪_F`
  set z : 𝒪ₖ := (γ - algebraMap 𝒪[F] 𝒪ₖ η) * algebraMap 𝒪[F] 𝒪ₖ ((hηu.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) *
    ((hyu.unit⁻¹ : 𝒪ₖˣ) : 𝒪ₖ) with hz
  have hηinv : (((hηu.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = (η : F)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have h : ((hηu.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * η = 1 := hηu.val_inv_mul
    have h' := congrArg Subtype.val h
    rwa [MulMemClass.coe_mul, OneMemClass.coe_one] at h'
  have hyinv : ((((hyu.unit⁻¹ : 𝒪ₖˣ) : 𝒪ₖ)) : K) = (y : K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have h : ((hyu.unit⁻¹ : 𝒪ₖˣ) : 𝒪ₖ) * y = 1 := hyu.val_inv_mul
    have h' := congrArg Subtype.val h
    rwa [MulMemClass.coe_mul, OneMemClass.coe_one] at h'
  have hzK : (z : K) = algebraMap F K c := by
    rw [hz, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_sub, coe_algebraMap_integers,
      coe_algebraMap_integers, hηinv, hyinv, map_inv₀, hc, hγK]
    field_simp
    ring
  obtain ⟨c', hc'⟩ := exists_eq_of_algebraMap_mem (K := K) (hzK ▸ z.2)
  -- `x = η (1 + c)` approximates `γ` modulo `ϖ ^ (k + 1)`
  apply hbest (η * (1 + c'))
  have hfac : γ - algebraMap 𝒪[F] 𝒪ₖ (η * (1 + c')) =
      (γ - algebraMap 𝒪[F] 𝒪ₖ η) * ((hyu.unit⁻¹ : 𝒪ₖˣ) : 𝒪ₖ) * (y - 1) := by
    apply Subtype.ext
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_sub,
      Subalgebra.coe_sub, Subalgebra.coe_one, coe_algebraMap_integers, coe_algebraMap_integers,
      hyinv, Subring.coe_mul, Subring.coe_add, Subring.coe_one, hc', map_mul, map_add, map_one,
      hc, hγK]
    field_simp
    ring
  rw [hfac, pow_succ]
  exact mul_dvd_mul (dvd_mul_of_dvd_left hη _) ((hdvd_iff _).mp hy1)

/-- **Howe factorization of principal units in tame extensions** (Waldspurger VII 4). For every
non-archimedean local field `F`, every finite extension `K/F` whose ramification index is
invertible in `𝒪_F`, and every `γ ∈ 𝔬_K` with `γ - 1 ∈ 𝔭_K` and `γ ∉ F`, there are `η ∈ 𝒪_F`
with `η - 1 ∈ 𝔭_F` and `δ, γ' ∈ K^×` such that `γ = η (1 + δ γ')`, `γ' = y` for some `y ∈ 𝔬_K`
with `y - 1 ∈ 𝔭_K`, `F(δ) ≠ F`, and `δ` is minimal over `F` as a generator of `F(δ)`. -/
def TamePrincipalHoweFactorizationStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (K : Type uE) [Field K] [Algebra F K] [FiniteDimensional F K],
    IsUnit ((subfieldRamificationIndex F K : ℕ) : 𝒪[F]) →
    ∀ γ : subfieldIntegers F K, γ - 1 ∈ subfieldMaximalIdeal F K →
      (γ : K) ∉ Set.range (algebraMap F K) →
      ∃ (η : 𝒪[F]) (δ γ' : Kˣ), η - 1 ∈ 𝓂[F] ∧
        (γ : K) = algebraMap F K (η : F) * (1 + δ * γ') ∧
        (∃ y : subfieldIntegers F K, (y : K) = γ' ∧ y - 1 ∈ subfieldMaximalIdeal F K) ∧
        F⟮(δ : K)⟯ ≠ ⊥ ∧ IsMinimalOver F F⟮(δ : K)⟯ (AdjoinSimple.gen F (δ : K))

/-- Proof of `TamePrincipalHoweFactorizationStatement`. -/
theorem tamePrincipalHoweFactorization : TamePrincipalHoweFactorizationStatement.{uF, uE} :=
  fun _ _ _ _ _ _ _ _ _ htame _ hγ1 hγ => exists_principalHoweFactorization htame hγ1 hγ

end Factorization

end Langlands.BaseChange.TamePrincipalHoweFactorization
