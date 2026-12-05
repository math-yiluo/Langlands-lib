import Langlands.Representation.NormalizedIntertwining.PairFactorExistence
import Langlands.Representation.RankinSelberg.LanglandsPairLFactorExistenceProof
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonFactorExistenceProof
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonUniverseComparisonProof

/-!
# Existence of the Rankin–Selberg factors of the normalizing factor: proof

For irreducible admissible blocks `π_i`, every pair `π_i × π̃_j` has its L-polynomial
(JPSS 1983, (9.4)) and its ε-monomial (Henniart 2002, §2.8) through Langlands data:
the contragredient of an irreducible admissible representation of `GL_n(F)` is
irreducible and admissible, and the ε-factor obtained with saturated block universes
is carried to the block universe of the target by the carrier-universe comparison.
-/

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Irreducible admissible representations of `GL_n(F)` and `GL_t(F)` with `n, t > 0`
have a Rankin–Selberg L-polynomial and ε-monomial through Langlands data. -/
theorem exists_blockPairFactors {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (hπ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible π.representation ∧ π.IsAdmissible)
    (hπ' : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible π'.representation ∧ π'.IsAdmissible) :
    ∃ (P : ℂ[X]) (e : ℂˣ × ℤ),
      IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P ∧
        IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π π' e := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨P, hP⟩ := RankinSelberg.langlandsPairLFactorExistence.{uF, uV, uV}
    p F ψ ν r s π π' hπ.1 hπ.2 hπ'.1 hπ'.2
  obtain ⟨e, he⟩ := RankinSelberg.langlandsPairEpsilonFactorExistence.{uF, uV, uV}
    p F ψ ν r s π π' hπ.1 hπ.2 hπ'.1 hπ'.2
  exact ⟨P, e, hP,
    RankinSelberg.langlandsPairEpsilonUniverseComparison.{uF, uV, uV}
      p F ψ ν.val r s π π' e he⟩

/-- The smooth contragredient of an irreducible admissible block is irreducible and
admissible. -/
theorem contragredientBlock_isIrreducible_isAdmissible {N : ℕ} {B : BlockShape N}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (j : Fin B.length)
    (hπ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π j).representation ∧ (π j).IsAdmissible) :
    letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible (contragredientBlock.{uF, uV} π j).representation ∧
      (contragredientBlock.{uF, uV} π j).IsAdmissible := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (B.size j)
  have hG := GeneralLinear.compactOpen_cofinal F F.canonicalTopologicalData (B.size j)
  exact ⟨(SmoothRep.isIrreducible_contragredient_iff hG (π j) hπ.2).mpr hπ.1,
    (SmoothRep.isAdmissible_contragredient_iff hG (π j)).mpr hπ.2⟩

/-- MW 1989, §I.1, p. 607, with JPSS 1983, (9.4), and Henniart 2002, §2.8: the
Rankin–Selberg L-polynomials and ε-monomials of the pairs `π_i × π̃_j`,
`(i, j) ∈ inv(σ)`, of irreducible admissible blocks exist. -/
theorem inversionPairFactorsExistence : InversionPairFactorsExistence.{uF, uV} := by
  intro p _ F ψ ν N B π hπ σ
  have key : ∀ i j : Fin B.length, ∃ (P : ℂ[X]) (e : ℂˣ × ℤ),
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (π i) (contragredientBlock π j) P ∧
        IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (π i) (contragredientBlock π j) e :=
    fun i j => exists_blockPairFactors F ψ ν (B.positive i) (B.positive j) (π i)
      (contragredientBlock π j) (hπ i)
      (contragredientBlock_isIrreducible_isAdmissible F π j (hπ j))
  choose L e hLe using key
  exact ⟨L, e, fun ij _ => hLe ij.1 ij.2⟩

end Langlands.NormalizedIntertwining
