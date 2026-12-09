import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphy
import Langlands.Representation.NormalizedIntertwining.DiscretePairPoles

/-!
# Reduction of Mœglin–Waldspurger §I.6.3 (ii) to the rank-one lemma and §I.6.3 (i)

Mœglin–Waldspurger (1989), §I.6.3, proof of the Lemma, printed pp. 622–624. Let `J`, `J'` be
the Speh blocks of `SpehPairHolomorphy`, `Π = (J, J')`, `σ` the transposition and
`s = (c, c')`. `SpehPairRankOneHolomorphyStatement` is the first step of MW's proof: if every
rank-one operator `N(σ, δ ⊗ δ', ·)` is holomorphic at `(c + x, c' + x')`, for `x` and `x'`
in the exponent lists `k/2, k/2 - 1, …, -k/2` and `k'/2, …, -k'/2` of the two blocks, then
`N(σ, Π, ·)` is holomorphic at `s`. `SpehPairIrreducibilityCriterionStatement` is the
implication "⇐" of MW §I.5, Lemma (ii), printed p. 613: if `N(σ, Π, ·)` is holomorphic at `s`
and `N(σ, σΠ, ·)` at `σs`, then `I(Π, s) = J[c] × J'[c']` is irreducible.
`UnlinkedSpehPairReductionStatement` says that these two statements, MW §I.4 (i)
(`DiscretePairPoleStatement`) and MW §I.6.3 (i) (`SpehPairDominationHolomorphyStatement`)
imply MW §I.6.3 (ii) (`UnlinkedSpehPairStatement`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.6.3, first step of the proof of the Lemma, printed p. 622. Let `δ`, `δ'` be
irreducible unitarizable square-integrable representations of `GL_n(F)` and `GL_{n'}(F)`, and
let `J`, `J'` be their Speh blocks for `k`, `k'` as in `SpehPairDominationHolomorphyStatement`:
`J` is isomorphic to the image of a value of `N(w, δ[k/2] ⊗ δ[k/2 - 1] ⊗ ⋯ ⊗ δ[-k/2], 0)`,
`w` the longest permutation, and likewise `J'`. Let `Π = (J, J')`, `σ` the transposition of
the two blocks, `s ∈ ℂ²`, and let `π = (δ, δ')` be the pair of square-integrable blocks on
`Shahidi.twoBlocks n n'`. If for all `j ≤ k` and `j' ≤ k'` the operator `N(σ, π, ·)` is
holomorphic at `(s_0 + k/2 - j, s_1 + k'/2 - j')`, then `N(σ, Π, ·)` is holomorphic at `s`. -/
def SpehPairRankOneHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)),
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation) →
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation) →
    ∀ (k k' : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn'))),
      (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) n hn)
          Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 0).representation)) →
      (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k' + 1) n' hn')
          Fin.revPerm (fun _ => δ') (fun j => (((k' : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 1).representation)) →
    ∀ (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn')),
      π 0 = δ → π 1 = δ' →
    ∀ s : Fin 2 → ℂ,
      let S := Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn')
      let σ : Equiv.Perm (Fin S.length) := Equiv.swap 0 1
      (∀ (j : Fin (k + 1)) (j' : Fin (k' + 1)),
        IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) π
          ![s 0 + (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ), s 1 + (((k' : ℝ) / 2 - (j' : ℕ) : ℝ) : ℂ)]) →
      IsNormalizedHolomorphicAt F ψ ν σ J s

/-- MW §I.5, Lemma (ii), printed p. 613, the implication "⇐", for the twisted Speh blocks of
`SpehPairDominationHolomorphyStatement`. With `δ`, `δ'`, `J`, `J'`, `Π = (J, J')`, `σ` and
`s ∈ ℂ²` as there, if `N(σ, Π, ·)` is holomorphic at `s` and `N(σ, σΠ, ·)` is holomorphic at
`σs`, then the induced representation `I(Π, s) = J[s_0] × J'[s_1]` is irreducible. -/
def SpehPairIrreducibilityCriterionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)),
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation) →
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation) →
    ∀ (k k' : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn'))),
      (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) n hn)
          Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 0).representation)) →
      (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k' + 1) n' hn')
          Fin.revPerm (fun _ => δ') (fun j => (((k' : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 1).representation)) →
    ∀ s : Fin 2 → ℂ,
      let S := Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn')
      let σ : Equiv.Perm (Fin S.length) := Equiv.swap 0 1
      IsNormalizedHolomorphicAt F ψ ν σ J s →
      IsNormalizedHolomorphicAt F ψ ν (B := permutedShape S σ) σ (permutedBlocks σ J)
        (permutedParameter σ s) →
        letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (induced F.canonicalTopologicalData _ J s).representation

/-- MW §I.6.3 (ii) follows from MW §I.4 (i), MW §I.6.3 (i), the rank-one step of the proof of
§I.6.3 and the implication "⇐" of MW §I.5 (ii). -/
def UnlinkedSpehPairReductionStatement : Prop :=
  DiscretePairPoleStatement.{uF, uV} →
  SpehPairDominationHolomorphyStatement.{uF, uV} →
  SpehPairRankOneHolomorphyStatement.{uF, uV} →
  SpehPairIrreducibilityCriterionStatement.{uF, uV} →
    UnlinkedSpehPairStatement.{uF, uV}

end Langlands.NormalizedIntertwining
