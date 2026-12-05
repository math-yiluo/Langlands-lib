import Langlands.Representation.RankinSelberg.LocalFieldSelfPairPoleStatements
import Langlands.BaseChange.SupercuspidalNormTwistedPairPolynomial
import Langlands.Representation.RankinSelberg.SupercuspidalPairPoleOrder
import Langlands.Representation.RankinSelberg.StableTwist.GammaCharacterChange
import Langlands.Representation.RankinSelberg.HighlyRamified.EssentialInput
import Langlands.Global.Factors.GLPoleRegionTransport
import Langlands.LocalField.CharZeroPadicRealization

/-!
# Proof: poles of supercuspidal Rankin–Selberg pairs over characteristic-zero local fields

Proves `LocalFieldSupercuspidalPairPolesStatement` (JPSS 1983, Proposition (8.1)) by realizing the
field as a p-adic field and applying the Library's equal-rank supercuspidal L-factor formula
`supercuspidalEqualRankLFactor`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RankinSelberg

open MeasureTheory HarmonicAnalysis GeneralLinear _root_.Polynomial

universe u uV uW

section Canonical

open GeneralLinear
open SupercuspidalLFactorCharacterization (isOfWhittakerType_of_isSupercuspidal)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance pairTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance pairGroup (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

private theorem isUnitarizable_of_canonicalSquareIntegrable {n : ℕ}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F.Carrier) V)
    (hπ : F.canonicalTopologicalData.IsSquareIntegrable π) (hi : π.IsIrreducible) :
    IsUnitarizable π := by
  let T := F.canonicalTopologicalData
  let := T.centralQuotientMeasurableSpace n
  have := T.centralQuotientBorelSpace n
  obtain ⟨μ, hμ⟩ := T.exists_isHaarMeasure_centralQuotient n
  let := hμ
  have htop := (glBlockCentralQuotientTopology p F T n).1
  let := htop.2.1
  let := htop.2.2.1
  let := htop.2.2.2.1
  let := T.centralQuotientHaar_rightInvariant n μ
  let := Langlands.isInvInvariant_of_isMulRightInvariant μ
  obtain ⟨-, c, -⟩ := hπ μ
  exact HarishChandraSchwartz.isUnitarizable_of_isSquareIntegrable
    (Subgroup.center (GeneralLinear n F.Carrier)) le_rfl μ c.acts
    (GeneralLinear.compactOpen_cofinal F T n)
    ((isSquareIntegrableModCentralSubgroup_center_iff π μ).mpr (hπ μ)) hi

set_option maxHeartbeats 1600000 in
/-- JPSS 1983, Proposition (8.1), at the canonical topology of a p-adic field. -/
theorem padicSupercuspidalPairPoles {r : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
    (τ' : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W)
    (hi : τ.IsIrreducible) (hs : IsSupercuspidal τ)
    (hq : F.canonicalTopologicalData.IsSquareIntegrable τ)
    (hi' : τ'.IsIrreducible) (hs' : IsSupercuspidal τ')
    (hq' : F.canonicalTopologicalData.IsSquareIntegrable τ')
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (Q : ℂ[X])
    (hQ : IsPadicSymmetricLPolynomial F ψ ν τ (smoothContragredient τ') Q) :
    Q.eval (F.canonicalTopologicalData.residueCardinality : ℂ) ≠ 0 ∧
      Q.rootMultiplicity 1 ≤ 1 ∧ (Q.IsRoot 1 ↔ Nonempty (τ.Equiv τ')) := by
  classical
  let T := F.canonicalTopologicalData
  let σ := smoothContragredient τ'
  have hiσ : σ.IsIrreducible :=
    ((supercuspidalContragredient p F T (r + 1) W τ' hs'.1.1).2 hs'.1).mpr hi'
  have hsσ : IsSupercuspidal σ := isSupercuspidal_smoothContragredient F T (r + 1) W τ' hs'
  have huτ : IsUnitarizable τ := isUnitarizable_of_canonicalSquareIntegrable F τ hq hi
  have huσ : IsUnitarizable σ :=
    isUnitarizable_of_canonicalSquareIntegrable F σ
      (T.isSquareIntegrable_smoothContragredient τ' hq') hiσ
  have hw := isOfWhittakerType_of_isSupercuspidal F ψ r (SmoothRep.of σ hsσ.1.1) hiσ hsσ
  obtain ⟨ν₀⟩ := HighlyRamified.nonempty_selfDualHaar F ψ
  obtain ⟨A, hA, hP⟩ := supercuspidalEqualRankLFactor p F ψ ν₀ r τ σ hi hs hiσ hw
  have hQA : Q = ∏ a ∈ A, (1 - C a * X) :=
    ((isPadicSymmetricLPolynomial_of_le le_rfl).mp hQ).unique_of_measure hP
  subst hQA
  have hbid : τ'.Equiv (smoothContragredient σ) :=
    (smoothBidual hs'.1.1).ofBijective
      ⟨smoothBidual_injective_of_compact_cofinal (compactOpen_cofinal F T (r + 1)) τ' hs'.1.1,
        smoothBidual_surjective_of_compact_cofinal (compactOpen_cofinal F T (r + 1)) τ' hs'.1⟩
  have hroot : (∏ a ∈ A, (1 - C a * X)).IsRoot 1 ↔ (1 : ℂ) ∈ A := by
    simp only [IsRoot, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one,
      Finset.prod_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨a, ha, h1⟩
      exact h1 ▸ ha
    · intro h1
      exact ⟨1, h1, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha heval
    have hun := IsContragredientTwistParameter.norm_eq_one F τ σ ((hA a).mp ha)
      hi hiσ hs.1 hsσ.1 huτ huσ
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at heval
    have he := congrArg norm heval
    rw [norm_one, norm_mul, hun, one_mul, Complex.norm_natCast] at he
    exact (Nat.ne_of_gt T.residueCardinality_gt_one) (by exact_mod_cast he.symm)
  · have h := lPolynomialPoleOrderAtZero_prod_one_sub_C_mul_X A
    unfold lPolynomialPoleOrderAtZero at h
    rw [h]
    split_ifs <;> omega
  · rw [hroot, one_mem_iff_of_supercuspidalTwistSet hA]
    constructor
    · rintro ⟨e⟩
      exact ⟨e.trans hbid.symm⟩
    · rintro ⟨e⟩
      exact ⟨e.trans hbid⟩

end Canonical

section General

variable {p : ℕ} [Fact p.Prime]

/-- The canonical statement transported to arbitrary topological data of a p-adic field, with the
all-field relations of the target statement. -/
private theorem topologicalDataSupercuspidalPairPoles (F : PadicField.{u} p)
    (T : F.TopologicalData) (r : ℕ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
      (τ' : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W),
      τ.IsIrreducible → GeneralLinear.IsSupercuspidal τ → JacquetLanglands.IsSquareIntegrable τ →
      τ'.IsIrreducible → GeneralLinear.IsSupercuspidal τ' →
      JacquetLanglands.IsSquareIntegrable τ' →
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (Q : ℂ[X]),
        AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν τ (smoothContragredient τ') Q →
        Q.eval ((LocalFieldData.ofInstances F.Carrier).residueCardinality : ℂ) ≠ 0 ∧
          Q.rootMultiplicity 1 ≤ 1 ∧ (Q.IsRoot 1 ↔ Nonempty (τ.Equiv τ')) := by
  obtain rfl := T.eq_canonicalTopologicalData
  intro V _ _ W _ _ τ τ' hi hs hq hi' hs' hq' ψ ν Q hQ
  exact padicSupercuspidalPairPoles F τ τ' hi hs hq hi' hs' hq' ψ ν Q hQ

end General

/-- JPSS 1983, Proposition (8.1), for square-integrable supercuspidal pairs of equal rank over a
nonarchimedean local field of characteristic zero. -/
theorem localFieldSupercuspidalPairPoles :
    LocalFieldSupercuspidalPairPolesStatement.{u, uV, uW} := by
  intro K _ _ _ _ _ n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  exact topologicalDataSupercuspidalPairPoles (CharZeroLocalField.padicField K)
    (CharZeroLocalField.topologicalData K) r

end Langlands.RankinSelberg
