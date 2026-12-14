import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLatticeProof
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryStableConjugator
import Langlands.Algebra.UnitConjugacyDescent

/-! # The norm conjugator over the unramified coefficient field -/
open NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open Langlands.CentralSimple Langlands.BaseChange.Unitary
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace KottwitzTriple
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
  (t : KottwitzTriple D p U.field.Carrier)

local notation "J" => U.field.Carrier
local notation "σ" => D.rationalInvolution
local notation "a₀" => (σ).underlyingUnit t.rational
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "N" => (t.norm (τ) r).val.1
local notation "ι" => U.embedding.restrictScalars ℚ

variable (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))

include hm in
omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem isConj_norm : IsConj (extendUnit (F := ℚ) J a₀) N := by
  let L := PadicAlgCl p
  let : Algebra J L := (ι).toRingHom.toAlgebra
  let : IsScalarTower ℚ J L := IsScalarTower.of_algebraMap_eq fun q => ((ι).commutes q).symm
  let : FiniteDimensional J (J ⊗[ℚ] A) := Module.Finite.of_basis ((Module.finBasis ℚ A).baseChange J)
  let e := Units.mapEquiv (gramCancelBaseChangeAlg (k := ℚ) (F := J) (E := L) (B := A)).toRingEquiv.toMulEquiv
  let x := extendUnit (F := ℚ) J a₀
  let y := N
  have h : IsConj (e (extendUnit L x)) (e (extendUnit L y)) := by
    have he (u : (J ⊗[ℚ] A)ˣ) : e (extendUnit L u) =
        Units.map (AlgebraInvolution.changeCoefficients (A := A)
          ((Algebra.ofId J L).restrictScalars ℚ)).toMonoidHom u :=
      gramCancelBaseChange_extendUnit u
    rw [he, he]
    obtain ⟨u, hu⟩ := isConj_iff.mp hm
    have heq := congrArg ((σ).baseChange L).underlyingUnit hu
    rw [map_mul, map_mul, map_inv] at heq
    have hx : Units.map (AlgebraInvolution.changeCoefficients (A := A)
        ((Algebra.ofId J L).restrictScalars ℚ)).toMonoidHom x =
        ((σ).baseChange L).underlyingUnit ((σ).diagonalPoints L t.rational) := by
      apply Units.ext
      change AlgebraInvolution.changeCoefficients ((Algebra.ofId J L).restrictScalars ℚ)
        ((1 : J) ⊗ₜ[ℚ] (a₀).val) = (1 : L) ⊗ₜ[ℚ] (a₀).val
      rw [AlgebraInvolution.changeCoefficients_tmul, map_one]
    rw [hx]
    exact isConj_iff.mpr ⟨((σ).baseChange L).underlyingUnit u, heq⟩
  apply Langlands.isConj_of_isConj_tensorProduct (k := J) (L := L)
  change IsConj (extendUnit L x) (extendUnit L y)
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using e.symm.toMonoidHom.map_isConj h

/-- An ordinary unit conjugating the rational entry to the ordered norm. -/
def normConjugator : (J ⊗[ℚ] A)ˣ := (isConj_iff.mp (isConj_norm U t hm)).choose

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem normConjugator_mul :
    (normConjugator U t hm).val * (1 ⊗ₜ[ℚ] (a₀).val) = (N).val * (normConjugator U t hm).val := by
  exact congrArg Units.val ((eq_mul_inv_iff_mul_eq).mp
    (isConj_iff.mp (isConj_norm U t hm)).choose_spec.symm).symm

/-- The transported period operator cancels right multiplication by the
rational entry, in the order needed for contravariant descent. -/
theorem normConjugator_period (x : J ⊗[ℚ] A) :
    (virtualPhi U t.delta)^[r] x * (normConjugator U t hm).val * (1 ⊗ₜ[ℚ] (a₀).val) =
      x * (normConjugator U t hm).val := by
  rw [mul_assoc, normConjugator_mul, ← mul_assoc, (virtualLatticeNorm D U t).1 x]

end KottwitzTriple
end Langlands.Shimura.PEL.KottwitzPointCount
