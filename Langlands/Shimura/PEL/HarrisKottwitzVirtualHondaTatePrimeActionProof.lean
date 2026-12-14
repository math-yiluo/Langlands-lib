import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePrimeAction
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTate

/-! # The rational Tate action on a virtual twist -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open Langlands.AbelianVariety
open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
open private FixedTuple.traitResidueCharP from Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTate

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private theorem tate_end_range {k : Type} [Field k] [IsAlgClosed k]
    (A : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (x : End0 A) :
    let T := Over.mk (𝟙 (Spec (.of k)))
    let V := Rational A T ℓ
    let ρ := rationalEndAction T ℓ A
    let ρ' := AlgHom.liftEquiv ℚ ℚ_[ℓ] (End0 A) (Module.End ℚ_[ℓ] V) ρ
    linearIntertwiners (ρ x) (ρ x) ≤ (extendRationalTateHomMapAt A A ℓ T).range →
      Function.Injective ρ' ∧ ∀ f, Commute f (ρ x) → f ∈ ρ'.range := by
  intro T V ρ ρ' h
  let e := (End.linearEquiv (R := ℚ) (X := Rationalization.of A)).baseChange ℚ ℚ_[ℓ] (End0 A) (Hom0 A A)
  let L := extendRationalTateHomMapAt A A ℓ T
  have he (z : ℚ_[ℓ] ⊗[ℚ] End0 A) : ρ' z = L (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul c y => rfl
    | add z w hz hw => rw [_root_.map_add, _root_.map_add, _root_.map_add, hz, hw]
  have hi := extendRationalTateHomMapAt_injective_at_identity A A ℓ hℓ
  constructor
  · intro y z hyz
    exact e.injective (hi ((he y).symm.trans (hyz.trans (he z))))
  intro f hf
  have hf' : f ∈ linearIntertwiners (ρ x) (ρ x) :=
    mem_linearIntertwiners_iff.mpr (fun z => DFunLike.congr_fun hf.eq z)
  obtain ⟨z, hz⟩ := h hf'
  exact ⟨e.symm z, (he _).trans ((congrArg L (e.apply_symm_apply z)).trans hz)⟩

theorem virtualTwistTate {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) (ℓ : ℕ) [Fact ℓ.Prime] : VirtualTwistTateStatement X ℓ := by
  intro hne
  let κ := LocalResidueClosure v.1
  let k₀ := ResidueField (CMIntegralTraitRing v.1)
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP k₀ p := FixedTuple.traitResidueCharP (v := v)
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k₀
  have hℓ : (ℓ : κ) ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((CharP.cast_eq_zero_iff κ p ℓ).mp h)).symm
  apply tate_end_range X.abelian ℓ hℓ X.frobenius
  obtain ⟨F, hF, B, i, hi⟩ := exists_virtualFrobeniusP_finiteModel (F := k₀) (k := κ) (p := p)
    X.φ (FixedTuple.traitGeometricSpectrumChar (v := v)) r X.arithmetic X.abelian X.twist X.period_pos
  let : Finite F := hF
  let : IsAlgClosure F κ := ⟨IsAlgClosure.isAlgClosed k₀, inferInstance⟩
  let : CharP F p := (Algebra.charP_iff F κ p).mpr inferInstance
  have hx : IsUnit (endPToEnd0 p X.abelian X.frobeniusP) := by
    rw [X.rational_frobeniusP]
    exact ⟨(Aut.unitsEndEquivAut (X := Rationalization.of X.abelian)).symm
      (Aut.of X.frobeniusIso), rfl⟩
  rw [← X.rational_frobeniusP]
  exact linearIntertwiners_le_range_of_central_genuine_factor (F := F) (k := κ)
    ℓ p X.abelian B i X.frobeniusP hx (ringChar.eq F p) hℓ hi

end Langlands.Shimura.PEL.KottwitzPointCount
