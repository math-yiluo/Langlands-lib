import Langlands.Covering.KazhdanPatterson.KPSUnitPowerDetectionStatement
import Langlands.ClassFieldTheory.Global.SUnitPowerDetection

/-! # Proof of the detection of powers of S-units

`kpSUnitPowerDetection` proves `KPSUnitPowerDetectionStatement`. The forward implication is
`Langlands.ClassFieldTheory.Global.SUnitPowerDetection.exists_pow_eq_of_mem_localPowers`, whose
archimedean hypothesis holds because the field is totally complex and whose hypothesis on `n`
outside `S` is the tameness of the places outside `S`; the global root is an `S`-unit because
`ℤᵐ⁰` has no torsion. The reverse implication takes the local images of a global power. -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open Langlands.ClassFieldTheory.Global (ideleCoordinate localPowers ideleCoordinate_unitEmbedding
  mem_localPowers_iff)
open Langlands.Global.Arithmetic.SUnitIndex (sUnits)
open IsDedekindDomain WithZero
open scoped NumberField

universe u

/-- In a totally complex number field, every unit of the completion at an archimedean place is
an `n`-th power, because that completion is isomorphic to `ℂ`. -/
theorem mem_powMonoidHom_range_of_isTotallyComplex {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (n : ℕ) [NeZero n] (w : NumberField.InfinitePlace K)
    (x : w.Completionˣ) :
    x ∈ (powMonoidHom n : w.Completionˣ →* w.Completionˣ).range := by
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (NumberField.IsTotallyComplex.isComplex w)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (e x) (NeZero.pos n)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hy
    exact x.ne_zero (e.injective (by rw [← hy, map_zero]))
  refine ⟨Units.mk0 (e.symm y) ((map_ne_zero e.symm).mpr hy0), ?_⟩
  apply Units.ext
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hy,
    RingEquiv.symm_apply_apply]

/-- At a finite place where the degree has absolute value one, the degree has valuation one. -/
theorem valuation_natCast_eq_one_of_mem_kpNumberFieldTamePlaces {K : Type u} [Field K]
    [NumberField K] (n : ℕ) (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    v.valuation K (n : K) = 1 := by
  have h : NumberField.HeightOneSpectrum.adicAbv K v (n : K) = 1 := hv
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h
  have h' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (v.valuation K (n : K)) = 1 := by
    exact_mod_cast h
  exact (WithZeroMulInt.toNNReal_eq_one_iff _ (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne').mp h'

/-- **Detection of powers of `S`-units.** Under the hypotheses of
`KPSUnitPowerDetectionStatement`, an `S`-unit is an `n`-th power at every place of `S` if and
only if it is the `n`-th power of an `S`-unit. -/
theorem kpSUnitPowerDetection : KPSUnitPowerDetectionStatement.{u} := by
  intro K _ _ _ n _ hζ S hS htame e
  constructor
  · intro hloc
    have hn : ∀ v ∉ S, v.valuation K (n : K) = 1 := fun v hv =>
      valuation_natCast_eq_one_of_mem_kpNumberFieldTamePlaces n v (htame v hv)
    have hfin : ∀ v ∈ S,
        Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (e : Kˣ) ∈
          (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range := by
      intro v hv
      have hcoord : ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (e : Kˣ)) =
          Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (e : Kˣ) :=
        Units.ext (ideleCoordinate_unitEmbedding v (e : Kˣ))
      rw [← hcoord]
      exact hloc v hv
    obtain ⟨c, hc⟩ :=
      Langlands.ClassFieldTheory.Global.SUnitPowerDetection.exists_pow_eq_of_mem_localPowers
        n hζ S hS hn (e : Kˣ) e.2
        (fun w => mem_powMonoidHom_range_of_isTotallyComplex n w _) hfin
    have hcS : c ∈ sUnits K S := by
      intro v hv
      have h0 : v.valuation K (c : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr c.ne_zero
      have hpow : v.valuation K (c : K) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hc]
        exact e.2 v hv
      rw [← exp_log h0] at hpow ⊢
      rw [← exp_nsmul, exp_eq_one] at hpow
      rw [exp_eq_one]
      exact (smul_eq_zero.mp hpow).resolve_left (NeZero.ne n)
    exact ⟨⟨c, hcS⟩, Subtype.ext hc⟩
  · rintro ⟨b, rfl⟩ v _
    refine (mem_localPowers_iff v n _).mpr
      ⟨ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (b : Kˣ)), ?_⟩
    rw [← map_pow, ← map_pow, Subgroup.coe_pow]

end Langlands.KazhdanPatterson
