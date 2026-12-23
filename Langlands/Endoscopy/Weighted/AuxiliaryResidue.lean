import Langlands.Galois.FiniteField.ComparisonProof
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite

/-! # Lifting arithmetic Frobenius above a finite residue field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.Galois.FiniteField

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  (F Ω : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω] [IsGalois F Ω]
  {K : Type*} [Field K] [Finite K]

/-- The residue map `φ` lies above `r` and intertwines `σ` with the
arithmetic power map over the residue field. -/
def IsResidueFrobenius (r : R →+* K) (φ : integralClosure R Ω →+* AlgebraicClosure K)
    (σ : Gal(Ω/F)) : Prop :=
  (∀ x : R, φ (algebraMap R (integralClosure R Ω) x) = algebraMap K _ (r x)) ∧
  ∀ x : integralClosure R Ω, φ (σ • x) = φ x ^ Nat.card K

private theorem integral_invariant :
    Algebra.IsInvariant R (integralClosure R Ω) Gal(Ω/F) := by
  constructor
  intro x hx
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x : Ω)).mpr
    (fun g => congrArg Subtype.val (hx g))
  have hi : IsIntegral R a :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R F Ω) (algebraMap F Ω).injective).mp
      (ha ▸ x.property)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨r, Subtype.ext ?_⟩
  exact (IsScalarTower.algebraMap_apply R F Ω r).trans
    ((congrArg (algebraMap F Ω) hr).trans ha)

attribute [local instance] Ideal.Quotient.field

set_option maxHeartbeats 600000 in
/-- Extend a residue map to the integral closure in a possibly infinite Galois
extension, with a Galois lift of arithmetic Frobenius at that extension of the place. -/
theorem exists_residue_frobenius (r : R →+* K) (hr : Function.Surjective r) :
    ∃ (φ : integralClosure R Ω →+* AlgebraicClosure K) (σ : Gal(Ω/F)),
      IsResidueFrobenius F Ω r φ σ := by
  let B := integralClosure R Ω
  let P := RingHom.ker r
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective r hr
  let e : (R ⧸ P) ≃+* K := RingHom.quotientKerEquivOfSurjective hr
  have : Finite (R ⧸ P) := Finite.of_injective e e.injective
  have : FaithfulSMul R B := by
    apply (faithfulSMul_iff_algebraMap_injective R B).mpr
    intro x y h
    apply IsFractionRing.injective R F
    apply (algebraMap F Ω).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val h
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/F) B := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro x
    have he : MulAction.stabilizer Gal(Ω/F) x = MulAction.stabilizer Gal(Ω/F) (x : Ω) := by
      ext
      exact Subtype.ext_iff
    rw [he]
    exact stabilizer_isOpen_of_isIntegral (x : Ω)
  have : Algebra.IsInvariant R B Gal(Ω/F) := integral_invariant F Ω
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Gal(Ω/F)) P Q (arithmetic (R ⧸ P) (B ⧸ Q))
  let := ((algebraMap K (AlgebraicClosure K)).comp e.toRingHom).toAlgebra
  let j : (B ⧸ Q) →ₐ[R ⧸ P] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q), σ.val, ?_, ?_⟩
  · intro x
    exact j.commutes (Ideal.Quotient.mk P x)
  · intro x
    have h : Ideal.Quotient.mk Q (σ.val • x) =
        arithmetic (R ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk Q x) :=
      DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)
    change j (Ideal.Quotient.mk Q (σ.val • x)) = j (Ideal.Quotient.mk Q x) ^ Nat.card K
    rw [h, arithmetic_apply, Nat.card_congr e.toEquiv, map_pow]

end Langlands.Endoscopy.Weighted
