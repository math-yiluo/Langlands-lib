import Langlands.Automorphic.DivisionGammaOrders
import Langlands.Representation.Conductor.SupercuspidalPadicConductorExponentProof
import Langlands.Representation.Conductor.SupercuspidalPadicGenericConductor
import Langlands.Representation.Conductor.PrincipalCongruence
import Langlands.Representation.RankinSelberg.AdjacentRankGammaData
import Langlands.Representation.RankinSelberg.EqualRankEpsilonCharacterChangeProof
import Langlands.Representation.RankinSelberg.GammaMultiplicativityProof
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof
import Langlands.Representation.RankinSelberg.PadicGenericGammaExpression
import Langlands.Representation.RankinSelberg.PairEpsilonExponentProof
import Langlands.Representation.RankinSelberg.SupercuspidalLFactorCharacterizationSupport
import Langlands.Representation.RankinSelberg.TemperedLFactorGamma
import Langlands.Representation.RankinSelberg.UnramifiedUnitaryPoleFreeProof

/-! # The matrix gamma order bounds the conductors of the inducing blocks -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Automorphic.DivisionHeckeClass.SplitMatrixGamma

open MeasureTheory HarmonicAnalysis Whittaker RankinSelberg GodementJacquet Conductor
open LocalFactor GeneralLinear
open RankinSelberg.SupercuspidalLFactorCharacterization
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local instance : NontriviallyNormedField F.Carrier := F.canonicalNormedField
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : NonarchimedeanAddGroup F.Carrier where
  is_nonarchimedean U hU := by
    obtain ⟨S, hS, hSU⟩ :=
      (IsLinearTopology.hasBasis_open_submodule
        (ValuativeRel.valuation F.Carrier).integer (M := F.Carrier)).mem_iff.mp hU
    exact ⟨⟨S.toAddSubgroup, hS⟩, hSU⟩
local instance : MeasurableSpace F.Carrier := borel F.Carrier
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance (n : ℕ) : IsTopologicalGroup (Langlands.GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

private abbrev trivialRankOne := rankOneCharacter (1 : F.Carrierˣ →* ℂˣ)

private theorem exists_newvector_le_gammaOrder
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {r : ℕ} (A : SmoothRep.{0, 0, 0} ℂ (Langlands.GeneralLinear (r + 1) F.Carrier))
    (hIrr : A.IsIrreducible) (hSc : IsSupercuspidal A.representation)
    {gam : RatFunc ℂ}
    (hgam : IsPadicSymmetricGammaFactor F ψ ν.val A.representation (trivialRankOne F) gam) :
    gam ≠ 0 ∧ ∃ a : ℕ, IsNewvectorConductor A.representation a ∧
      (a : ℤ) + ((r + 1 : ℕ) : ℤ) * F.canonicalTopologicalData.additiveConductor ψ ≤
        orderAtZero gam := by
  have hψ := isGeneric_of_isSupercuspidal F ψ r A hIrr hSc
  obtain ⟨b, hb⟩ := UnramifiedUnitary.exists_scale_hasIntegerConductor F ψ
  let ψ₀ := ψ.scale b
  have hψ₀ := isGeneric_of_isSupercuspidal F ψ₀ r A hIrr hSc
  obtain ⟨a, ha, hnew, -⟩ := genericConductor_isNewvectorConductor_of_supercuspidalPadic F
    supercuspidalPadicConductorExponent ψ₀ hb A.representation hψ₀ hSc
  let σ₁ := trivialRankOne F
  have h₁ := UniformRankOneTwist.isGeneric_rankOneCharacter_one F ψ
  have h₁₀ := UniformRankOneTwist.isGeneric_rankOneCharacter_one F ψ₀
  let e := genericSymmetricEpsilonData F ψ ν.val ν.property A.representation σ₁ hψ h₁
  have he : IsPadicPairEpsilonFactor F ψ ν.val A.representation σ₁ e :=
    (isPadicSymmetricEpsilonFactor_of_le (Nat.zero_le r)).mp
    (genericSymmetricEpsilonData_isPadic F ψ ν.val ν.property A.representation σ₁ hψ h₁)
  have heq : genericConductor F ψ A.representation hψ = a :=
    (genericPairConductor_eq_of_pairEpsilonExponentStatement F
      (pairEpsilonExponentReduction equalRankEpsilonCharacterChange) A.representation σ₁
      ψ ψ₀ hψ h₁ hψ₀ h₁₀).trans ha
  have heq' : (a : ℤ) = e.2 - ((r + 1 : ℕ) : ℤ) * F.canonicalTopologicalData.additiveConductor ψ :=
    heq.symm.trans (genericConductor_eq F ψ A.representation hψ ν.val ν.property he)
  let P := genericSymmetricLPolynomial F ψ ν.val A.representation σ₁ hψ h₁
  let D := genericSymmetricDualLPolynomial F ψ ν.val A.representation σ₁ hψ h₁
  have hP : P.coeff 0 = 1 := genericSymmetricLPolynomial_coeff_zero F ψ ν.val
    A.representation σ₁ hψ h₁
  have hD : D ≠ 0 := by
    have h := genericSymmetricDualLPolynomial_coeff_zero F ψ ν.val A.representation σ₁ hψ h₁
    change D.coeff 0 = 1 at h
    intro hD
    simp [hD] at h
  have hG := hgam.unique (genericSymmetricGammaUnit_isPadic F ψ ν.val ν.property
    A.representation σ₁ hψ h₁)
  have hG0 : gam ≠ 0 := hG.symm ▸
    (genericSymmetricGammaUnit F ψ ν.val ν.property A.representation σ₁ hψ h₁).ne_zero
  have hExpression : gam = rationalGammaExpression (residueReflection F) e.1 e.2 P D :=
    hG.trans (genericSymmetricGammaUnit_eq_expression F ψ ν.val ν.property A.representation σ₁ hψ h₁)
  refine ⟨hG0, a, hnew, ?_⟩
  rw [hExpression, orderAtZero_rationalGammaExpression _ _ _ _ _ hP hD]
  have hdeg : 0 ≤ (D.natDegree : ℤ) := Int.natCast_nonneg _
  omega

set_option maxHeartbeats 2000000 in
/-- The order of the matrix gamma factor of a normalized product is bounded below
by the sum of the block newvector conductors plus the rank times the additive conductor. -/
theorem exists_blockLevels_le_gammaOrder (k l : ℕ) (r : Fin l → ℕ)
    (total : ∑ i, (r i + 1) = k + 1)
    (A : ∀ i, SmoothRep.{0, 0, 0} ℂ (Langlands.GeneralLinear (r i + 1) F.Carrier))
    (hIrr : ∀ i, (A i).IsIrreducible) (hSc : ∀ i, IsSupercuspidal (A i).representation)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {P D : Polynomial ℂ} {c : ℂˣ} {m : ℤ}
    (hdata : GodementJacquet.Padic.NormalizedMatrixFunctionalEquationData F ψ ν.val
      (F.canonicalNormalizedProductInduced (succBlockShape r total)
        (fun i => (A i).representation)) P D c m) :
    ∃ a : Fin l → ℕ,
      (∀ i, ∀ b : ℕ, a i ≤ b →
        ∃ v : A i, v ≠ 0 ∧ ∀ g ∈ principalLevelSubgroup F.Carrier (r i) b,
          (A i).representation g v = v) ∧
      (∑ i, (a i : ℤ)) + ((k + 1 : ℕ) : ℤ) * F.canonicalTopologicalData.additiveConductor ψ ≤
        orderAtZero (rationalGammaExpression (residueReflection F) c m P D) := by
  classical
  let σ₁ := trivialRankOne F
  let ρ := F.canonicalNormalizedProductInduced (succBlockShape r total)
    (fun i => (A i).representation)
  have hA (i : Fin l) := isOfWhittakerType_of_isSupercuspidal F ψ (r i) (A i) (hIrr i) (hSc i)
  have h₁ := isOfWhittakerType_of_isGeneric F
    (UniformRankOneTwist.isGeneric_rankOneCharacter_one F ψ)
  have hρ := normalizedProductWhittakerType p F ψ k l r total
    (fun i => (A i).representation) hA
  obtain ⟨G, hG, hprod⟩ := gammaMultiplicativity.{0, 0, 0} p F ψ ν 0 k l r total
    σ₁ (fun i => (A i).representation) h₁ hA
  have hΓ := RankinSelberg.Padic.gammaData_rankOne_of_matrix F ψ ν.val ν.property
    ρ hρ P D c m hdata
  have hi (i : Fin l) := exists_newvector_le_gammaOrder F ψ ν (A i) (hIrr i) (hSc i)
    ((TemperedLFactorGamma.symmetricGammaFactor_swap F ψ ν.val σ₁
      (A i).representation h₁ (hA i) _).mp (hG i))
  rw [hΓ.unique ((TemperedLFactorGamma.symmetricGammaFactor_swap F ψ ν.val σ₁ ρ h₁ hρ _).mp
    hprod), orderAtZero_prod Finset.univ G (fun i _ => (hi i).1)]
  choose a ha hle using fun i => (hi i).2
  refine ⟨a, ?_, ?_⟩
  · intro i b hb
    obtain ⟨v, hv, hfix⟩ := (Submodule.ne_bot_iff _).mp
      (principalLevelFixedVectors_ne_bot_of_levelFixedVectors (A i).representation hb (ha i).1)
    exact ⟨v, hfix, fun g hg => hv ⟨g, hg⟩⟩
  · have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle i)
    have htotal : (∑ i, ((r i + 1 : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) total
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, htotal] using hsum

end Langlands.Automorphic.DivisionHeckeClass.SplitMatrixGamma
