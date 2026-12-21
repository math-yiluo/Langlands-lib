import Langlands.Endoscopy.GenericIntertwining.TwoBlockTargetTest
import Langlands.Endoscopy.GenericIntertwining.TwoBlockWhittakerTarget
import Langlands.Endoscopy.GenericIntertwining.TwoBlockShahidiRelation
import Langlands.Endoscopy.GenericIntertwining.TwoBlock
import Langlands.Representation.NormalizedIntertwining.CocycleGammaLeviReduction
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentDualFactors
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientReductionProof
import Langlands.Representation.Shahidi.LeviUniformLocalCoefficientGammaProof
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientEvaluationProof
import Langlands.Representation.Classification.TemperedUnitarityGenericityProof

/-! # The signed two-block coefficient for Shahidi's block shape

For two irreducible tempered blocks `π₀`, `π₁` arranged in Shahidi's two-block shape, the gamma
factor times the Jacquet family of the exchanged induction on an intertwining integral equals the
Jacquet family of the source induction, on a right half-plane of parameters. -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Whittaker HarmonicAnalysis BlockModels RankinSelberg
open _root_.Polynomial

universe u v

/-- A nonzero polynomial does not vanish at `q^{-(1-z)}` once `Re z` is large. -/
theorem exists_re_eval_reflected_spectralPoint_ne_zero (q : ℕ) (hq : 1 < q) (P : ℂ[X])
    (hP : P ≠ 0) :
    ∃ R : ℝ, ∀ z : ℂ, R < z.re → P.eval (spectralPoint q (1 - z)) ≠ 0 := by
  classical
  set M : ℝ := (P.roots.map fun r => ‖r‖).sum with hM
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : 0 < q := by omega
  have hlog : 0 < Real.log q := Real.log_pos hq1
  refine ⟨1 + M / Real.log q, fun z hz h0 => ?_⟩
  have hroot : spectralPoint q (1 - z) ∈ P.roots := (Polynomial.mem_roots hP).mpr h0
  have hle : ‖spectralPoint q (1 - z)‖ ≤ M :=
    Multiset.single_le_sum (fun x hx => by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg r) _ (Multiset.mem_map_of_mem _ hroot)
  have hnorm : ‖spectralPoint q (1 - z)‖ = Real.exp (Real.log q * (z.re - 1)) := by
    rw [spectralPoint, Complex.norm_natCast_cpow_of_pos hq0,
      Real.rpow_def_of_pos (by exact_mod_cast hq0)]
    congr 2
    simp only [Complex.sub_re, Complex.one_re, neg_sub]
  have hgt : M < Real.log q * (z.re - 1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hlog).mp (by linarith)
  have hexp := Real.add_one_le_exp (Real.log q * (z.re - 1))
  rw [hnorm] at hle
  linarith

/-- The scalar identity behind the signed coefficient formula. If the two Jacquet functionals
are `κ`- and `κ'`-multiples of the normalized ones, the test values `κ l = σ₀ W` and
`κ' l = σ₁ W` hold with `l ≠ 0`, the local coefficient relation `σ₀⁻¹ c Λ' = d Λ` holds, and the
gamma value is `σ₁⁻¹ (c / d)`, then the gamma value times the target value is the source value. -/
theorem signedCoefficient_algebra {g G X X' κ κ' Λ Λ' σ₀ σ₁ c d l W : ℂ}
    (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hd : d ≠ 0) (hl : l ≠ 0)
    (hS : κ * l = σ₀ * W) (hT : κ' * l = σ₁ * W)
    (hrel : σ₀⁻¹ * c * Λ' = d * Λ) (hg : g = G) (hG : G = σ₁⁻¹ * (c * d⁻¹))
    (hX : X = κ * Λ) (hX' : X' = κ' * Λ') :
    g * X' = X := by
  subst hX hX' hg hG
  have hkey : κ * σ₁ = κ' * σ₀ := by
    have h0 : (κ * σ₁ - κ' * σ₀) * l = 0 := by linear_combination σ₁ * hS - σ₀ * hT
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hl)
  linear_combination (-(c * d⁻¹ * Λ' * σ₀⁻¹ * σ₁⁻¹)) * hkey -
      (c * d⁻¹ * Λ' * σ₁⁻¹ * κ') * mul_inv_cancel₀ hσ₀ +
      (c * d⁻¹ * Λ' * σ₀⁻¹ * κ) * mul_inv_cancel₀ hσ₁ +
      (d⁻¹ * κ) * hrel + (κ * Λ) * mul_inv_cancel₀ hd

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

local instance : MeasurableSpace F.Carrier := borel F.Carrier

local instance : BorelSpace F.Carrier := ⟨rfl⟩

/-- The Rankin–Selberg L-polynomial of a pair of blocks is symmetric in the pair. -/
theorem isBlockPairLPolynomial_comm {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {r t : ℕ}
    {A : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {D : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (t + 1) F.Carrier)} {P : ℂ[X]}
    (h : IsBlockPairLPolynomial.{u, v} F ψ ν A D P) :
    IsBlockPairLPolynomial.{u, v} F ψ ν D A P := by
  obtain ⟨hA, hD, hall⟩ := h
  exact ⟨hD, hA, fun d e hd he =>
    (RankinSelberg.Padic.isPadicSymmetricLPolynomial_comm F ψ ν.val _ _ P).mp (hall e d he hd)⟩

variable {m n : ℕ} (π₀ : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))

set_option maxHeartbeats 1000000 in
/-- The signed two-block coefficient formula for Shahidi's block shape: for irreducible
tempered blocks `π₀`, `π₁` and the Jacquet families `Ω`, `Ω'` of the source and exchanged
inductions built from one Whittaker functional `ω` of the inducing tensor product, the gamma
factor `γ(s₀ - s₁)` of the pair factors `L`, `e`, `Pd` times `Ω'(A f)` equals `Ω(f)` for every
intertwining integral `A` of the transposition, on a right half-plane of `s₀ - s₁`. -/
theorem twoBlockCoefficient_shahidi
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hπ : ∀ i, ((π) i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered ((π) i).representation)
    [MeasurableSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    [BorelSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    (ω : Module.Dual ℂ (BlockTensor T₀ B₀ π))
    (Ω : ∀ s, functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F B₀).ind (leviAction F B₀ π s)))
    (Ω' : ∀ s, functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F (permutedShape B₀ τ)).ind
        (leviAction F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) s)))
    (h : JacquetFamily F B₀ π ψ ν.val.measure ω Ω)
    (h' : JacquetFamily F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) ψ
      ν.val.measure (ω.comp (tensorReindex (T := T₀) (B := B₀) π τ).symm.toLinearMap) Ω')
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ) (Pd : ℂ[X])
    (hL : IsInversionPairFactors.{u, v} F ψ ν (B := B₀) τ π L e)
    (hPd : IsBlockPairLPolynomial.{u, v} F ψ ν (contragredientBlock (B := B₀) π (0 : Fin 2))
      ((π) (1 : Fin 2)) Pd)
    (hPd0 : Pd ≠ 0) :
    ∃ c : ℝ, ∀ s : Fin 2 → ℂ, c < (s 0 - s 1).re →
      ∀ A : InducedMap T₀ B₀ π s (permutedBlocks (T := T₀) (B := B₀) τ π)
          (permutedParameter (B := B₀) τ s),
        IsIntertwiningIntegral (T := T₀) (B := B₀) ν.val.measure τ π s A →
        ∀ f : induced T₀ B₀ π s,
          TwoBlock.gamma F L e Pd (s 0 - s 1) *
            (Ω' (permutedParameter (B := B₀) τ s)).val
              (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
                (permutedParameter (B := B₀) τ s) (A f)) =
            (Ω s).val (source F B₀ π s f) := by
  classical
  -- The case analyses below run against the goal `False`, which keeps them cheap.
  refine Classical.byContradiction fun hneg => ?_
  have hν : SigmaFinite ν.val.measure := inferInstance
  -- Genericity and central characters of the blocks.
  have h₀ : π₀.representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered π₀.representation := hπ 0
  have h₁ : π₁.representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered π₁.representation := hπ 1
  have hg₀ : IsGeneric ψ m π₀.representation :=
    (Classification.temperedUnitarityAndGenericity.{u, v} F F.canonicalTopologicalData m π₀
      h₀.1 h₀.2).2 ψ
  have hg₁ : IsGeneric ψ n π₁.representation :=
    (Classification.temperedUnitarityAndGenericity.{u, v} F F.canonicalTopologicalData n π₁
      h₁.1 h₁.2).2 ψ
  obtain ⟨ω₀, hω₀⟩ := exists_hasScalarCharacter_of_irreducible π₀ h₀.1 h₀.2.isAdmissible
  obtain ⟨ω₁, hω₁⟩ := exists_hasScalarCharacter_of_irreducible π₁ h₁.1 h₁.2.isAdmissible
  have hωc : ∀ k, Classification.HasScalarCharacter ((π) k).representation GeneralLinear.scalar
      (![ω₀, ω₁] k) := by
    intro k
    fin_cases k
    exacts [hω₀, hω₁]
  -- Whittaker data of the blocks and of the two inductions.
  have hA := isOfWhittakerType_of_isGeneric F hg₀
  have hB := isOfWhittakerType_of_isGeneric F hg₁
  obtain ⟨ℓ₀, hℓ₀⟩ := hg₀.2.2
  obtain ⟨ℓ₁, hℓ₁⟩ := hg₁.2.2
  have hW : ∀ z : ℂ, IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation
          π₁.representation 1)) :=
    shahidiTwistedPairInduced_whittakerType ψ hA hB
  have hW' : ∀ z : ℂ, IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation
          π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation
          π₀.representation 1)) :=
    fun z => shahidiTwistedPairInduced_whittakerType ψ hB hA (-z)
  -- The Jacquet functionals of both orderings.
  obtain ⟨J, hJ, -, f₀, -, hf₀⟩ := balancedShahidiJacquetAnalytic p F m n π₀ π₁ ψ hA hB
    ⟨ℓ₀.val, ℓ₀.property⟩ ⟨ℓ₁.val, ℓ₁.property⟩ hℓ₀ hℓ₁ (rectangularMeasure ν.val (n + 1) (m + 1))
  obtain ⟨J', hJ', -, f₁, -, hf₁⟩ := balancedShahidiJacquetAnalytic p F n m π₁ π₀ ψ hB hA
    ⟨ℓ₁.val, ℓ₁.property⟩ ⟨ℓ₀.val, ℓ₀.property⟩ hℓ₁ hℓ₀ (rectangularMeasure ν.val (m + 1) (n + 1))
  have hJne : ∀ z, (J z).val ≠ 0 := fun z h0 =>
    one_ne_zero ((hf₀ z).symm.trans (LinearMap.congr_fun h0 (f₀ z)))
  have hJ'ne : ∀ z, (J' z).val ≠ 0 := fun z h0 =>
    one_ne_zero ((hf₁ z).symm.trans (LinearMap.congr_fun h0 (f₁ z)))
  -- Shahidi's local coefficient and its gamma factor.
  obtain ⟨C, G, hC, hG, hCG⟩ :=
    Shahidi.leviPinnedLocalCoefficientReduction.{u, max u v}
      Shahidi.leviUniformLocalCoefficientGamma Shahidi.leviPinnedLocalCoefficientEvaluation
      p F ψ ν m n π₀.representation π₁.representation hg₀ hg₁ ω₁ hω₁
  obtain ⟨R₁, hR₁⟩ := leviCoefficientEquation_of_isIntertwiningIntegral π₀ π₁ ν.val hν hωc ψ hW
    hW' ⟨ℓ₀.val, ℓ₀.property⟩ ⟨ℓ₁.val, ℓ₁.property⟩ hℓ₀ hℓ₁
    (rectangularMeasure ν.val (n + 1) (m + 1)) (rectangularMeasure ν.val (m + 1) (n + 1))
    J hJ J' hJ' C (hC.2 ℓ₀.val ℓ₀.property ℓ₁.val ℓ₁.property hℓ₀ hℓ₁)
  -- The gamma factor of the pair factors.
  have hi : permutationInversions 2 τ = {(0, 1)} :=
    permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  have hm01 : ((0 : Fin 2), (1 : Fin 2)) ∈ permutationInversions 2 τ := by simp [hi]
  obtain ⟨hP01, he01⟩ := hL (0, 1) hm01
  have hP01' : IsBlockPairLPolynomial.{u, v} F ψ ν π₀
      (contragredientBlock (B := B₀) π (1 : Fin 2)) (L 0 1) := hP01
  have hPd' : IsBlockPairLPolynomial.{u, v} F ψ ν π₁
      (contragredientBlock (B := B₀) π (0 : Fin 2)) Pd :=
    isBlockPairLPolynomial_comm (r := m) (t := n) hPd
  obtain ⟨G', hG', hG'eval⟩ := exists_blockPairGammaFactor_of_factors F ψ ν π₀ π₁
    h₁.2.isAdmissible hP01' hPd' he01
  have hGG : G = G' :=
    hG.unique (isPadicSymmetricGammaFactor_of_isBlockPairGammaFactor hg₀ hg₁ hG')
  obtain ⟨R₂, hR₂⟩ := exists_re_eval_reflected_spectralPoint_ne_zero
    F.canonicalTopologicalData.residueCardinality
    F.canonicalTopologicalData.residueCardinality_gt_one Pd hPd0
  have hγ : ∀ z : ℂ, R₂ < z.re → TwoBlock.gamma F L e Pd z =
      RatFunc.eval (RingHom.id ℂ)
        (spectralPoint F.canonicalTopologicalData.residueCardinality z) G' := by
    intro z hz
    have ha := hR₂ z hz
    have hrel := hG'eval z ha
    simp only [TwoBlock.gamma, polynomialGammaExpression]
    rw [div_inv_eq_mul]
    linear_combination (-(Pd.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
        (1 - z)))⁻¹) * hrel +
      RatFunc.eval (RingHom.id ℂ)
        (spectralPoint F.canonicalTopologicalData.residueCardinality z) G' *
        mul_inv_cancel₀ ha
  -- The signs.
  have hσ₀0 : ((ω₀ (-1) : ℂˣ) : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hσ₁0 : ((ω₁ (-1) : ℂˣ) : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hGC : G = (((ω₁ (-1) : ℂˣ) : ℂ) ^ (m + 1))⁻¹ • C := by
    rw [hCG, smul_smul, inv_mul_cancel₀ hσ₁0, one_smul]
  -- A test vector on which the Whittaker functional of the pair does not vanish.
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ℓ₀.val v₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hℓ₀ (LinearMap.ext fun x => (hcon x).trans (LinearMap.zero_apply x).symm)
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, ℓ₁.val v₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hℓ₁ (LinearMap.ext fun x => (hcon x).trans (LinearMap.zero_apply x).symm)
  have hlam : Shahidi.pairFunctional ℓ₀.val ℓ₁.val (Shahidi.pairTensor v₀ v₁) ≠ 0 := by
    rw [Shahidi.pairFunctional_pairTensor]
    exact mul_ne_zero hv₀ hv₁
  -- The half-plane.
  refine hneg ⟨max R₁ R₂, fun s hs A hA f => ?_⟩
  refine Classical.byContradiction fun hne => ?_
  have hs1 : R₁ < (s 0 - s 1).re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs2 : R₂ < (s 0 - s 1).re := lt_of_le_of_lt (le_max_right _ _) hs
  have hR := hR₁ s hs1
  obtain ⟨hden, hrel⟩ := hR
  have E1 := hrel A hA f
  have hκex := source_eq_mul_leviSourceFunctional π₀ π₁ ψ J s (hW _) (hJne _) (Ω s)
  obtain ⟨κ, hκ⟩ := hκex
  have hκ'ex := target_eq_mul_leviTargetFunctional π₀ π₁ ψ J' s (hW' _) (hJ'ne _)
    (Ω' (permutedParameter (B := B₀) τ s))
  obtain ⟨κ', hκ'⟩ := hκ'ex
  have hS := source_coefficient_test π₀ π₁ hωc ψ ν.val ℓ₀.val ℓ₁.val J s (hJ (s 0 - s 1)) h κ hκ
    (Shahidi.pairTensor v₀ v₁)
  have hT := target_coefficient_test_reindex π₀ π₁ hωc ψ ν.val ℓ₀.val ℓ₁.val J' s
    (hJ' (-(s 0 - s 1))) ω h' κ' hκ' (Shahidi.pairTensor v₀ v₁)
  have hGx : RatFunc.eval (RingHom.id ℂ)
      (spectralPoint F.canonicalTopologicalData.residueCardinality (s 0 - s 1)) G' =
      (((ω₁ (-1) : ℂˣ) : ℂ) ^ (m + 1))⁻¹ *
        (C.num.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (s 0 - s 1)) *
          (C.denom.eval
            (spectralPoint F.canonicalTopologicalData.residueCardinality (s 0 - s 1)))⁻¹) := by
    rw [← hGG, hGC, Langlands.Conductor.ratFunc_eval_smul hden, ← div_eq_mul_inv,
      ratFunc_num_div_denom]
  exact hne (signedCoefficient_algebra hσ₀0 hσ₁0 hden hlam hS hT E1 (hγ _ hs2) hGx (hκ f)
    (hκ' (A f)))

end Padic

end Langlands.Endoscopy.GenericIntertwining
