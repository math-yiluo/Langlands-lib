import Langlands.Correspondence.Laumon.CompleteDVRPowerSeries
import Langlands.LocalField.LaurentSeries
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AtPrime.Extension
import WeilConjectures.RingTheory.CompletionOfDVR

open IsLocalRing MonoidWithZeroHom.ValueGroup₀
open scoped WithZero Topology

namespace Langlands.Henniart.Laumon

universe u v

private theorem denseRange_of_approximates_powerSeries {K k : Type*} [Field K] [Field k]
    (j : K →+* LaurentSeries k) (g : PowerSeries k → LaurentSeries k)
    (hg : g = algebraMap (PowerSeries k) (LaurentSeries k))
    (h : ∀ (f : PowerSeries k) (n : ℕ), ∃ a : K,
      Valued.v (j a - g f) ≤ WithZero.exp (-(n : ℤ))) :
    DenseRange j := by
  let S := j.fieldRange.topologicalClosure
  have hf (f : PowerSeries k) : g f ∈ S := by
    change g f ∈ closure (Set.range j)
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
    let δ : (ℤᵐ⁰)ˣ := Units.map embedding.toMonoidHom γ
    obtain ⟨n, hn⟩ := exists_pow_lt₀ (show WithZero.exp (-1 : ℤ) < 1 by decide) δ
    have hn' : WithZero.exp (-(n : ℤ)) < embedding γ.val := by
      change WithZero.exp (-(n : ℤ)) < δ.val
      simpa only [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one] using hn
    obtain ⟨a, ha⟩ := h f n
    refine ⟨j a, hγ ?_, ⟨a, rfl⟩⟩
    exact (Valuation.restrict_lt_iff_lt_embedding _).mpr (ha.trans_lt hn')
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (PowerSeries k) x
  change _ ∈ S
  rw [← hg]
  exact S.div_mem (hf a) (hf b)

set_option maxHeartbeats 450000 in
private theorem exists_laurent_embedding_dvr (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Finite (ResidueField A)] (hchar : ringChar K ≠ 0) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Finite κ) (j : K →+* LaurentSeries κ),
      DenseRange j ∧ ∀ a : A,
        Valued.v (j (algebraMap A K a)) ≤ (1 : ℤᵐ⁰) ∧
          (Valued.v (j (algebraMap A K a)) < (1 : ℤᵐ⁰) ↔ a ∈ maximalIdeal A) := by
  let m := maximalIdeal A
  let D := AdicCompletion m A
  let d : A →+* D := algebraMap A D
  have hfg : m.FG := m.fg_of_isNoetherianRing
  have : IsHausdorff m A := IsHausdorff.of_isLocalRing m A (maximalIdeal.isMaximal A).ne_top
  have hd : Function.Injective d := AdicCompletion.of_injective m A
  obtain ⟨hD, hDvr⟩ := AdicCompletion.isDiscreteValuationRing A
  have hmax : maximalIdeal D = m.map d := AdicCompletion.maximalIdeal_eq_map_of_fg hfg
  let κ := ResidueField D
  have : Finite κ :=
    Finite.of_surjective (ResidueField.map d) (AdicCompletion.residueField_map_bijective A).2
  have : CharP A (ringChar K) := (algebraMap A K).charP (IsFractionRing.injective A K) _
  have : CharP D (ringChar K) := (d.charP_iff hd _).mp inferInstance
  have hcharD : ringChar D ≠ 0 := (ringChar.eq D (ringChar K)) ▸ hchar
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπD : Irreducible (d π) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    rw [hmax]
    change (maximalIdeal A).map d = _
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨e, _, _⟩ := exists_powerSeriesEquiv_of_completeDVR D hcharD hπD
  have hemax : (maximalIdeal D).map e.symm.toRingHom = maximalIdeal (PowerSeries κ) :=
    IsLocalRing.map_maximalIdeal_of_surjective e.symm.toRingHom e.symm.surjective
  let f : A →+* PowerSeries κ := e.symm.toRingHom.comp d
  let g := algebraMap (PowerSeries κ) (LaurentSeries κ)
  have hjinj : Function.Injective (g.comp f) :=
    (IsFractionRing.injective _ _).comp (e.symm.injective.comp hd)
  let j : K →+* LaurentSeries κ := IsFractionRing.lift hjinj
  have hj (a : A) : j (algebraMap A K a) = g (f a) := IsFractionRing.lift_algebraMap hjinj a
  refine ⟨κ, inferInstance, inferInstance, j, ?_, ?_⟩
  · apply denseRange_of_approximates_powerSeries j g rfl
    intro z n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m n (e z))
    have hdiff : d a - e z ∈ maximalIdeal D ^ n := by
      rw [hmax, ← Ideal.map_pow, ← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
        AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, sub_eq_zero]
      have hle : m ^ n ≤ m ^ n • (⊤ : Ideal A) := by simp
      rw [← AdicCompletion.factor_evalₐ_eq_eval m (d a) hle,
        ← AdicCompletion.factor_evalₐ_eq_eval m (e z) hle]
      apply congrArg (Ideal.Quotient.factor hle)
      change AdicCompletion.evalₐ m n (AdicCompletion.of m A a) = _
      simpa only [AdicCompletion.evalₐ_of] using ha
    have hmem := Ideal.mem_map_of_mem e.symm.toRingHom hdiff
    rw [Ideal.map_pow, hemax,
      PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hmem
    have hdiv : PowerSeries.X ^ n ∣ f a - z := by
      rw [map_sub] at hmem
      change PowerSeries.X ^ n ∣ f a - e.symm (e z) at hmem
      rwa [RingEquiv.symm_apply_apply] at hmem
    refine ⟨algebraMap A K a, ?_⟩
    rw [hj, ← map_sub, LaurentSeries.coe_algebraMap]
    exact (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero κ _).mpr
      (PowerSeries.X_pow_dvd_iff.mp hdiv)
  · intro a
    rw [hj]
    refine ⟨(LaurentSeries.val_le_one_iff_eq_coe κ _).mpr ⟨f a, rfl⟩, ?_⟩
    rw [LaurentSeries.valuation_def,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    change f a ∈ (PowerSeries.idealX κ).asIdeal ↔ a ∈ m
    have hideal : (PowerSeries.idealX κ).asIdeal = maximalIdeal (PowerSeries κ) :=
      (PowerSeries.maximalIdeal_eq_span_X).symm
    have : IsLocalHom d := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
    have : IsLocalHom e.symm.toRingHom :=
      IsLocalHom.of_surjective e.symm.toRingHom e.symm.surjective
    have : IsLocalHom f := RingHom.isLocalHom_comp e.symm.toRingHom d
    rw [hideal, ← Ideal.mem_comap]
    rw [IsLocalRing.maximalIdeal_comap f]

set_option maxHeartbeats 450000 in
/-- The positive-characteristic fraction field of a Dedekind domain embeds densely in a
Laurent series field at a nonzero place with finite residue field. Reduction of this
embedding has kernel the given place. -/
theorem exists_laurent_embedding_at_place (R : Type u) (K : Type v) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥) [Finite (R ⧸ p)]
    (hchar : ringChar K ≠ 0) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Finite κ) (j : K →+* LaurentSeries κ),
      DenseRange j ∧ ∀ r : R,
        Valued.v (j (algebraMap R K r)) ≤ (1 : ℤᵐ⁰) ∧
          (Valued.v (j (algebraMap R K r)) < (1 : ℤᵐ⁰) ↔ r ∈ p) := by
  let A := Localization.AtPrime p
  let l : A →+* K := IsLocalization.lift (M := p.primeCompl) (g := algebraMap R K)
    fun s ↦ IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (p.primeCompl_le_nonZeroDivisors s.property))
  let : Algebra A K := l.toAlgebra
  have : IsScalarTower R A K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq _ r).symm
  have : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl A K
  have : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp A
  have : Finite (ResidueField A) := Finite.of_equiv (R ⧸ p)
    (IsLocalization.AtPrime.equivQuotMaximalIdeal p A).toEquiv
  obtain ⟨κ, hκ, hfinite, j, hd, hj⟩ := exists_laurent_embedding_dvr A K hchar
  refine ⟨κ, hκ, hfinite, j, hd, fun r ↦ ?_⟩
  simpa only [← IsScalarTower.algebraMap_apply R A K,
    IsLocalization.AtPrime.to_map_mem_maximal_iff A p] using hj (algebraMap R A r)

end Langlands.Henniart.Laumon
