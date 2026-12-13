import Langlands.AbelianScheme.FiniteDvrExtensionSpectralIntegers
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Finite extensions of p-adic traits inside the algebraic closure -/

noncomputable section

open IsLocalRing Langlands.LocalGalois

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AbelianScheme.CM

variable (p : ℕ) [Fact p.Prime]

/-- The norm integers in the base field are the p-adic integers. -/
def padicIntegers : baseIntegers ℚ_[p] ≃+* ℤ_[p] :=
  RingEquiv.subringCongr (show (baseIntegers ℚ_[p]).toSubring = PadicInt.subring p by
    ext x
    rfl)

theorem padicDvr : IsDiscreteValuationRing (baseIntegers ℚ_[p]) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (padicIntegers p).symm

attribute [local instance] padicDvr

variable {K : Type} [Field K] [Algebra ℚ_[p] K] [Module.Finite ℚ_[p] K]

/-- Extend the given embedding across the finite extension, retaining integrality
and the residue field properties of its DVR. -/
theorem extendTrait (i : K →ₐ[ℚ_[p]] PadicAlgCl p)
    (E : FiniteDvrExtension (extensionIntegers ℚ_[p] K) K) :
    ∃ j : E.fractionField →+* PadicAlgCl p,
      j.comp (algebraMap K E.fractionField) = i.toRingHom ∧
      (∀ a, (PadicAlgCl.valued p).v (j (algebraMap E.ring E.fractionField a)) ≤ 1) ∧
      CharZero E.ring ∧ Finite (ResidueField E.ring) ∧ CharP (ResidueField E.ring) p := by
  let M := E.fractionField
  let : Algebra ℚ_[p] M := ((algebraMap K M).comp (algebraMap ℚ_[p] K)).toAlgebra
  let : IsScalarTower ℚ_[p] K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite K M := E.finite
  let : Module.Finite ℚ_[p] M := Module.Finite.trans K M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ_[p] M).injective
  obtain ⟨j, hj⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := M) i
  let e := E.spectralIntegersEquiv
  let e₀ := (ResidueField.mapEquiv (padicIntegers p)).trans PadicInt.residueField
  let e₁ := ResidueField.mapEquiv e
  let S := extensionIntegers ℚ_[p] M
  have h₀ : Finite (ResidueField (baseIntegers ℚ_[p])) := Finite.of_equiv _ e₀.symm.toEquiv
  have h₁ : Finite (ResidueField S) := ResidueField.finite_of_finite h₀
  let f := (e₁.symm.toRingHom.comp (algebraMap (ResidueField (baseIntegers ℚ_[p]))
    (ResidueField S))).comp e₀.symm.toRingHom
  refine ⟨j.toRingHom, RingHom.ext fun x => DFunLike.congr_fun hj x, fun a => ?_,
    ?_, Finite.of_equiv _ e₁.symm.toEquiv, charP_of_injective_ringHom f.injective p⟩
  · exact (extensionIntegersMap j (e a)).property
  · exact charZero_of_inj_zero fun n hn => by
      apply (show (n : M) = 0 ↔ n = 0 from Nat.cast_eq_zero).mp
      rw [← map_natCast (algebraMap E.ring M), hn, map_zero]

end Langlands.AbelianScheme.CM
