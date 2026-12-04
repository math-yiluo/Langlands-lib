import Langlands.BaseChange.AuxiliaryMatchingCore
import Langlands.BaseChange.AuxiliaryCoefficientUniverse
import Langlands.BaseChange.AuxiliaryUnramifiedIntegers
import Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement
import Langlands.BaseChange.ExactNormCentralizer
import Langlands.ClassFieldTheory.Local.NormExistenceClosedSupport
import Langlands.LocalField.Topology

/-!
# The auxiliary matching pair for cyclic automorphic induction

Proof of `CyclicInductionAuxiliaryMatchingStatement` (Henniart–Herb, *Automorphic induction
for GL(n)*, Theorem 7.9, printed p. 172, and Appendix A.1–A.5, printed pp. 185–189) from the
construction `ResidueRigidity.auxiliaryMatching_core`.
-/

noncomputable section

set_option linter.overlappingInstances false

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified Langlands.QuotientIntegration
open Langlands.Hecke Langlands.JacquetLanglands Langlands.TraceFormula MeasureTheory
open ValuativeRel Langlands.BaseChange.ResidueRigidity Langlands.BaseChange.AuxiliaryTransfer

universe u v uV uW

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The number of pairs `i < j` in `Fin d` is `d (d - 1) / 2`. -/
theorem pairCount_mul_two (d : ℕ) : pairCount d * 2 = d * (d - 1) := by
  unfold pairCount
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => d - 1 - i) d, ← Finset.sum_range_id_mul_two d]
  congr 1
  exact (Finset.sum_range_reflect (fun i => i) d)

/-- The two central-character exponents agree modulo `d`. -/
theorem kappa_pow_pairCount {G : Type*} [CommGroup G] (x : G) {d : ℕ} (hd : x ^ d = 1)
    (m : ℕ) : x ^ (m * m * pairCount d) = x ^ (m * d * (d - 1) / 2) := by
  rcases Nat.eq_zero_or_pos m with hk | hk
  · subst hk
    simp
  obtain ⟨k', rfl⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, (k' + 1) * k' = 2 * t := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k'
    exact ⟨t, by rw [mul_comm]; omega⟩
  have hP := pairCount_mul_two d
  have hN : (k' + 1) * d * (d - 1) / 2 = (k' + 1) * pairCount d := by
    rw [mul_assoc, ← hP, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
  have hK : (k' + 1) * (k' + 1) * pairCount d =
      (k' + 1) * pairCount d + d * (t * (d - 1)) := by
    have h2 : d * (t * (d - 1)) = t * (pairCount d * 2) := by rw [hP]; ring
    rw [h2]
    have h3 : (k' + 1) * (k' + 1) * pairCount d =
        (k' + 1) * pairCount d + (k' + 1) * k' * pairCount d := by ring
    rw [h3, ht]
    ring
  rw [hN, hK, pow_add, pow_mul x d, hd, one_pow, mul_one]

/-- **Henniart–Herb, Theorem 7.9** for an unramified cyclic extension of p-adic fields: the
auxiliary matching pair of supercuspidal coefficient combinations. -/
theorem cyclicInductionAuxiliaryMatching :
    CyclicInductionAuxiliaryMatchingStatement.{u, v, uV, uW} := by
  intro p _ F E _ _ _ σ₀ d m hσ hm hram κ hκ b e₀ he₀ he χ μG _ μH _
  classical
  set T := F.canonicalTopologicalData with hTdef
  set S := E.canonicalTopologicalData with hSdef
  have hfin : Module.finrank F.Carrier E.Carrier = d := hσ.2.1
  have : T2Space F.Carrier := T.fieldT2
  have : T2Space E.Carrier := S.fieldT2
  have : IsModuleTopology F.Carrier E.Carrier := isModuleTopology_padic_extension F E
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have : Fintype (E.Carrier ≃ₐ[F.Carrier] E.Carrier) := Fintype.ofFinite _
  have : LocallyCompactSpace (GeneralLinear (m * d) F.Carrier) :=
    T.generalLinearLocallyCompactSpace (m * d)
  have : SecondCountableTopology (GeneralLinear (m * d) F.Carrier) :=
    T.generalLinearSecondCountableTopology (m * d)
  have : LocallyCompactSpace (GeneralLinear m E.Carrier) := S.generalLinearLocallyCompactSpace m
  have : SecondCountableTopology (GeneralLinear m E.Carrier) :=
    S.generalLinearSecondCountableTopology m
  have : Finite (IsLocalRing.ResidueField 𝒪[F.Carrier]) := T.finite_residueField
  have : Finite (IsLocalRing.ResidueField 𝒪[E.Carrier]) := S.finite_residueField
  have : Fintype (IsLocalRing.ResidueField 𝒪[F.Carrier]) := Fintype.ofFinite _
  have : Fintype (IsLocalRing.ResidueField 𝒪[E.Carrier]) := Fintype.ofFinite _
  -- an integral basis
  obtain ⟨b', hb'⟩ := PadicField.TopologicalData.exists_integralBasis T S
  set b₀ := b'.reindex (finCongr hfin) with hb₀def
  have hmemF : ∀ x : F.Carrier, x ∈ 𝒪[F.Carrier] →
      algebraMap F.Carrier E.Carrier x ∈ 𝒪[E.Carrier] := fun x hx =>
    (PadicField.TopologicalData.relativeIntegerMap T S ⟨x, hx⟩).2
  have hb₀ : IsIntegralBasis b₀ := by
    refine ⟨fun x => ?_, fun x => ⟨fun hx => ?_, hmemF x⟩⟩
    · rw [hb' x]
      simp only [hb₀def, Module.Basis.repr_reindex_apply]
      exact ⟨fun h i => h _, fun h i => by simpa using h ((finCongr hfin) i)⟩
    · by_contra hxO
      have hx0 : x ≠ 0 := fun h0 => hxO (by rw [h0]; exact zero_mem _)
      have hv : 1 < valuation F.Carrier x := by
        rw [Valuation.mem_integer_iff, not_le] at hxO
        exact hxO
      have hyO : x⁻¹ ∈ 𝒪[F.Carrier] := by
        rw [Valuation.mem_integer_iff, map_inv₀]
        exact (inv_le_one₀ (zero_lt_one.trans hv)).2 hv.le
      have hunit : IsUnit (PadicField.TopologicalData.relativeIntegerMap T S ⟨x⁻¹, hyO⟩) := by
        refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F.Carrier E.Carrier x, hx⟩, ?_⟩
        apply Subtype.ext
        change algebraMap F.Carrier E.Carrier x⁻¹ * algebraMap F.Carrier E.Carrier x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      have hu := (isUnit_map_iff (PadicField.TopologicalData.relativeIntegerMap T S) _).1 hunit
      obtain ⟨u, hu⟩ := hu
      have h1 : valuation F.Carrier x⁻¹ = 1 := by
        have h2 : ((u : 𝒪[F.Carrier]) : F.Carrier) = x⁻¹ := by rw [hu]
        rw [← h2]
        exact Valuation.Integers.one_of_isUnit (Valuation.integer.integers _) u.isUnit
      rw [map_inv₀, inv_eq_one] at h1
      exact absurd h1 hv.ne'
  -- uniformizers
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F.Carrier]
  have hϖ' := PadicField.TopologicalData.irreducible_relativeIntegerMap T S hram.symm hϖ
  -- the residue fields
  have hcard : Fintype.card (IsLocalRing.ResidueField 𝒪[E.Carrier]) =
      Fintype.card (IsLocalRing.ResidueField 𝒪[F.Carrier]) ^ d := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hfin]
    exact PadicField.TopologicalData.residueCardinality_eq_pow_finrank T S hram.symm
  -- the character `κ`
  have hκu : ∀ v : F.Carrierˣ, valuation F.Carrier (v : F.Carrier) = 1 → κ v = 1 := by
    intro v hv
    have hmem : v ∈ T.unitSubgroup :=
      (Valuation.mem_unitGroup_iff F.Carrier (ValuativeRel.valuation F.Carrier) v).2 hv
    have hord := (ClassFieldTheory.Local.mem_unitSubgroup_iff_ord_eq_zero F T v).1 hmem
    have hN : v ∈ LocalClassField.normSubgroup F.Carrier E.Carrier :=
      (LocalClassField.unramifiedNormMembership p F E T S hram.symm v).2 (by
        rw [hord]
        exact dvd_zero _)
    rw [← hκ] at hN
    exact hN
  have hκd : ∀ c : F.Carrierˣ, κ c ^ d = 1 := by
    intro c
    rw [← map_pow]
    have hN : c ^ d ∈ LocalClassField.normSubgroup F.Carrier E.Carrier := by
      refine ⟨Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom c, ?_⟩
      apply Units.ext
      change Algebra.norm F.Carrier (algebraMap F.Carrier E.Carrier (c : F.Carrier)) = _
      rw [Algebra.norm_algebraMap, hfin, Units.val_pow_eq_pow_val]
    rw [← hκ] at hN
    exact hN
  -- the central character on `GL_{md}(F)`
  set χ' : F.Carrierˣ →* Circle := χ.toMonoidHom * κ ^ (m * d * (d - 1) / 2) with hχ'def
  have hχ' : IsOpen ((χ'.ker : Subgroup F.Carrierˣ) : Set F.Carrierˣ) := by
    have hχo : IsOpen ((χ.toMonoidHom.ker : Subgroup F.Carrierˣ) : Set F.Carrierˣ) :=
      χ.locallyConstant.isOpen_fiber 1
    refine Subgroup.isOpen_mono (H₁ := χ.toMonoidHom.ker ⊓ T.unitSubgroup) ?_ (by
      rw [Subgroup.coe_inf]
      exact hχo.inter (ClassFieldTheory.Local.isOpen_unitSubgroup F T))
    rintro v ⟨hv1, hv2⟩
    have hκv : κ v = 1 := hκu v
      ((Valuation.mem_unitGroup_iff F.Carrier (ValuativeRel.valuation F.Carrier) v).1 hv2)
    rw [MonoidHom.mem_ker, hχ'def, MonoidHom.mul_apply, MonoidHom.pow_apply, hκv, one_pow,
      mul_one]
    exact hv1
  obtain ⟨φ, f, hφspan, hφloc, hφcpt, hφscal, hfspan, hfloc, hfcpt, hfscal, hφreg, hfreg, hmatch,
    γ, hγ, hnv⟩ := auxiliaryMatching_core hσ hm hb₀ b hϖ hϖ'
      (PadicField.TopologicalData.relativeIntegerMap_coe T S ϖ) hcard κ hκ hκu he₀ he χ' hχ'
      μG μH
  refine ⟨φ, f, ⟨span_isSupercuspidalCoefficient_le F (m * d) hφspan, hφloc, hφcpt, ?_⟩,
    ⟨span_isSupercuspidalCoefficient_le E m hfspan, hfloc, hfcpt, ?_⟩, hφreg, hfreg, hmatch,
    γ, hγ, hnv⟩
  · intro z g
    rw [hφscal z g]
  · intro c g
    change f (fieldScalar m c * g) = _
    rw [hfscal c g]
    congr 1
    rw [hχ'def, MonoidHom.mul_apply, MonoidHom.pow_apply, Circle.coe_mul, Circle.coe_pow,
      ← Circle.coe_pow, kappa_pow_pairCount (κ c) (hκd c) m, Circle.coe_pow, mul_inv,
      ← mul_assoc, mul_comm (((κ c : Circle) : ℂ) ^ _), mul_assoc, mul_inv_cancel₀
        (pow_ne_zero _ (Circle.coe_ne_zero _)), mul_one]

end Langlands.BaseChange
