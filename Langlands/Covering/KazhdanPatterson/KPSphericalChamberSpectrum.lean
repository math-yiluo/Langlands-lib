import Langlands.Covering.KazhdanPatterson.KPSphericalJacquetCharacter
import Langlands.BaseChange.UnramifiedWeylJacquetSupport.Weyl
import Langlands.BaseChange.WeylSphericalTraceReplacement

/-! # Spherical spectra from diagonal character values -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape Unramified BaseChange BaseChange.WeylJacquet
open Correspondence Classical

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2

variable {p : ℕ} [Fact p.Prime] (F : PadicField p) {r : ℕ}
local notation "D" => F.canonicalTopologicalData

set_option maxHeartbeats 1000000 in
private theorem kp_borelJacquet_has_weight {A : AutomorphicObject F r.succPNat}
    (hs : fixedVectors A.obj.representation (sphericalSubgroup F r) ≠ ⊥) :
    ∃ z, z ∈ borelJacquetMultiset F (r := r) A.obj.representation := by
  let ρ := A.obj.representation
  let W := borelJacquetIntegralFixed F (r := r) ρ
  let := kp_borelJacquet_nontrivial F A.obj.isSmooth hs
  let e : W ≃ₗ[ℂ] (singletons (r+1)).JacquetModule ρ :=
    (LinearEquiv.ofEq _ _ (kp_borelJacquetIntegralFixed_eq_top F A.property.1 hs)).trans
      Submodule.topEquiv
  let : Nontrivial W := e.symm.injective.nontrivial
  let hfd := finiteDimensional_borelJacquetIntegralFixed F (r := r) ρ A.property.2
  have h := borelJacquetWeightTrace p F r _ ρ hfd 0
  by_contra! hnone
  have hempty : borelJacquetMultiset F (r := r) ρ = 0 := Multiset.eq_zero_of_forall_notMem hnone
  rw [hempty, Multiset.map_zero, Multiset.sum_zero, show Multiplicative.ofAdd (0 : Fin (r+1) → ℤ) = 1 from rfl, map_one,
    LinearMap.trace_one] at h
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := W)).ne' :
    (Module.finrank ℂ W : ℂ) ≠ 0) h

private theorem kp_spectrum_of_weight {A : AutomorphicObject F r.succPNat}
    {s : Eigenvalues (r + 1)} (hs : HasSphericalSpectrum F A s)
    {z : Fin (r+1) → ℂˣ} (hz : z ∈ borelJacquetMultiset F (r := r) A.obj.representation) :
    Eigenvalues.ofTuple z = s := by
  obtain ⟨a, rfl, _, hsub⟩ := hs
  have hle := borelJacquetMultiset_le_of_subquotient F
    (SphericalExistence.principalSeriesOfTuple_isAdmissible F a) A.property.2 hsub
  rw [principalSeries_borelJacquetMultiset] at hle
  obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hle hz)
  exact Eigenvalues.ofTuple_reindex a w

private theorem kp_eval_weights {n : ℕ} (m : Multiset (Fin n → ℂˣ)) (w : StrictWeight n) :
    strictWeightCharacterEvaluation n (jacquetWeightMultiplicities 1 m).coefficients w =
      (m.map (fun b => ∏ i, (b i : ℂ) ^ w.val i)).sum := by
  rw [strictWeightCharacterEvaluation_jacquetWeightMultiplicities, one_smul]
  simp only [tupleWeightCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
    Units.coe_prod, Units.val_zpow_eq_zpow_val]
  rfl

/-- The character expression on all strict weights determines the Satake parameter
of a spherical constituent, without a genericity assumption. -/
theorem kp_spherical_spectrum_eq_of_chamberTrace
    {A : AutomorphicObject F r.succPNat} {A' : AutomorphicObject F r.succPNat}
    {s s' : Eigenvalues (r + 1)} (hs : HasSphericalSpectrum F A s)
    (hs' : HasSphericalSpectrum F A' s')
    (h : ∀ ν : Fin (r + 1) → ℤ, StrictAnti ν →
      kpSphericalChamberTrace F A.obj.representation ν =
        kpSphericalChamberTrace F A'.obj.representation ν) : s = s' := by
  let m := borelJacquetMultiset F (r := r) A.obj.representation
  let m' := borelJacquetMultiset F (r := r) A'.obj.representation
  let factor := fun w : StrictWeight (r+1) =>
    (Real.sqrt (((D).residueCardinality : ℝ) ^ (-regularElementaryRho w.val)) : ℂ)
  have hne (w) : factor w ≠ 0 := by
    have hq : 0 < (D).residueCardinality := Nat.zero_lt_one.trans (D).residueCardinality_gt_one
    unfold factor
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (zpow_pos (Nat.cast_pos.mpr hq) _)).ne'
  have he := strictWeightCharacterCoefficients_eq factor hne
    (jacquetWeightMultiplicities 1 m).coefficients (jacquetWeightMultiplicities 1 m').coefficients
    (fun w => by rw [kp_eval_weights, kp_eval_weights]; exact h w.val w.property)
  obtain ⟨z, hz⟩ := kp_borelJacquet_has_weight F (A := A) (by obtain ⟨_, _, ha, _⟩ := hs; exact ha)
  have hz' : z ∈ m' := by
    have hez := DFunLike.congr_fun he (tupleWeightCharacter z)
    simp only [JacquetWeightMultiplicities.coefficients, Finsupp.mapRange_apply,
      jacquetWeightMultiplicities, pow_one, Multiset.toFinsupp_apply, Nat.cast_inj] at hez
    have hm : tupleWeightCharacter z ∈ m.map tupleWeightCharacter := Multiset.mem_map_of_mem _ hz
    have hm' := Multiset.count_pos.mpr hm
    rw [hez] at hm'
    obtain ⟨a, ha, heq⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hm')
    exact tupleWeightCharacter_injective heq ▸ ha
  exact (kp_spectrum_of_weight F hs hz).symm.trans (kp_spectrum_of_weight F hs' hz')

end Langlands.KazhdanPatterson
