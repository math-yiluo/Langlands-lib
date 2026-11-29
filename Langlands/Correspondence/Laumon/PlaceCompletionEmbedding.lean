import Langlands.MathlibBase
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Embedding a separable closure with prescribed valuation center -/

open IsLocalRing
open scoped Pointwise

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 450000 in
/-- A valuation on a separably closed extension of the fraction field can be pulled
back to a prescribed prime of the integral closure above its center. -/
theorem exists_separableClosure_equiv_at_place
    {R K Ω L Γ : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω] [IsSepClosure K Ω]
    [Field L] [Algebra K L] [IsSepClosed L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (p : Ideal R)
    (Q : Ideal (integralClosure R Ω)) [Q.IsPrime]
    (hQ : Q.comap (algebraMap R (integralClosure R Ω)) = p)
    (hv : ∀ r : R, v (algebraMap K L (algebraMap R K r)) ≤ 1 ∧
      (v (algebraMap K L (algebraMap R K r)) < 1 ↔ r ∈ p)) :
    ∃ e : Ω ≃ₐ[K] separableClosure K L, ∀ b : integralClosure R Ω,
      v (e b : L) ≤ 1 ∧ (b ∈ Q ↔ v (e b : L) < 1) := by
  let B := integralClosure R Ω
  let S := v.valuationSubring
  let f : R →+* L := (algebraMap K L).comp (algebraMap R K)
  let fS : R →+* S := f.codRestrict S.toSubring fun r ↦ (hv r).1
  let e₁ := IsSepClosure.equiv K Ω (separableClosure K L)
  let i₁ := (separableClosure K L).val.comp e₁.toAlgHom
  have hieq (r : R) : i₁ (algebraMap R Ω r) = f r := by
    rw [IsScalarTower.algebraMap_apply R K Ω, i₁.commutes]
    rfl
  have hiB (b : B) : v (i₁ b) ≤ 1 := by
    apply (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp
    exact IsIntegral.map_of_comp_eq fS i₁.toRingHom (RingHom.ext fun r ↦ (hieq r).symm)
      b.property
  let g : B →+* S := (i₁.toRingHom.comp B.val.toRingHom).codRestrict S.toSubring hiB
  let P := (maximalIdeal S).comap g
  have : P.IsPrime := Ideal.comap_isPrime g _
  have hP (b : B) : b ∈ P ↔ v (i₁ b) < 1 := v.mem_maximalIdeal_iff
  have hPp : P.comap (algebraMap R B) = p := by
    ext r
    change algebraMap R B r ∈ P ↔ r ∈ p
    rw [hP, show i₁ (algebraMap R B r : B) = f r from hieq r]
    exact (hv r).2
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/K) B := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro b
    have heq : MulAction.stabilizer Gal(Ω/K) b = MulAction.stabilizer Gal(Ω/K) (b : Ω) := by
      ext σ
      exact Subtype.ext_iff
    rw [heq]
    exact stabilizer_isOpen_of_isIntegral (b : Ω)
  have : Algebra.IsInvariant R B Gal(Ω/K) := by
    constructor
    intro b hb
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : Ω)).mpr
      (fun σ ↦ congrArg Subtype.val (hb σ))
    have ha' : IsIntegral R a :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K Ω) (algebraMap K Ω).injective).mp
        (ha ▸ b.property)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ha'
    refine ⟨r, Subtype.ext ?_⟩
    exact (IsScalarTower.algebraMap_apply R K Ω r).trans
      ((congrArg (algebraMap K Ω) hr).trans ha)
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := R) (G := Gal(Ω/K)) P Q (hPp.trans hQ.symm)
  refine ⟨τ.symm.trans e₁, fun b ↦ ⟨hiB (τ⁻¹ • b), ?_⟩⟩
  rw [hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact hP (τ⁻¹ • b)

end Langlands.Henniart.Laumon
