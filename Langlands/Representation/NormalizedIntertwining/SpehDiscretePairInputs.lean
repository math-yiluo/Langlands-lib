import Langlands.Representation.NormalizedIntertwining.SpehPairDominationInputs

/-!
# Steps of the proof of Mœglin–Waldspurger §I.6.2, Lemma (i)

Mœglin–Waldspurger (1989), §I.6.2, printed pp. 618–621. MW prove part (i) of the Lemma of
§I.6.2, stated in the Library as `SpehDiscretePairHolomorphyStatement`, by induction on the
length of the Speh block `J(δ, a, b)`. For a block of length `k + 1`, granting the lemma for
the shorter blocks of the same `δ` and `δ'`:

* `SpehDiscretePairSimplePoleStatement`: the operator `N(σ, (J, J'), ·)` has at most a simple
  pole at `s`, along the hyperplane `s'_0 - s'_1 = s_0 - s_1` (MW pp. 619–620: the diagram (1)
  and the steps (2), (3), (4)).
* `SpehDiscretePairResidueStatement`: the residue of `N(σ, (J, J'), ·)` at `s` along that
  hyperplane is zero (MW pp. 620–621: the residue factors through
  `d × d' × J(δ, a + 1, b)`, which receives no nonzero morphism from the induced
  representation, (5)–(8)). Here `d'` and `d` are the essentially square-integrable
  representations of the union and of the intersection of two linked segments (MW §I.6.1);
  when the intersection is empty, which happens at the upper endpoint of the pole condition of
  (4) (printed p. 619), the factor `d` is omitted (MW §I.6.1, printed p. 615).
* `SpehDiscretePairReductionStatement`: the two statements imply
  `SpehDiscretePairHolomorphyStatement`.

`IsSpehDiscretePairPoint` is the condition on `s` in `SpehDiscretePairHolomorphyStatement`,
and `SpehDiscretePairHolomorphicBelow` is the induction hypothesis. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- The condition on `s = (c, c')` in `SpehDiscretePairHolomorphyStatement` for a Speh block
of length `k + 1`: `ρ ⊗ |det|^(i Im(c - c')) ≅ ρ'` and `Re c + k/2 + |t - t'| = Re c'`, with
`t = (Δ.length - 1)/2` and `t' = (Δ'.length - 1)/2`. It depends on `s` only through
`c - c'`. -/
def IsSpehDiscretePairPoint {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF})
    (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (k : ℕ) (s : Fin 2 → ℂ) : Prop :=
  let y : ℝ := (s 0 - s 1).im
  let t : ℝ := ((Δ.length : ℝ) - 1) / 2
  let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
  (∃ h : Δ'.rank = Δ.rank, letI := F.canonicalTopologicalData.topology
    Nonempty (SmoothRep.twist
      (F.canonicalTopologicalData.determinantComplexPower Δ.rank (Complex.I * (y : ℂ)))
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower Δ.rank
        (Complex.I * (y : ℂ))) ρ.obj ≅ h ▸ ρ'.obj)) ∧
    (s 0).re + (k : ℝ) / 2 + |t - t'| = (s 1).re

/-- The conclusion of `SpehDiscretePairHolomorphyStatement` for the Speh blocks of length at
most `k` of fixed `δ` and `δ'`: for every `j < k`, every pair `(J, J')` of Speh blocks for
`(δ, j)` and `(δ', 0)` and every `s` with `IsSpehDiscretePairPoint … j s`, the operator
`N(σ, (J, J'), ·)` of the transposition `σ` is holomorphic at `s`. This is the induction
hypothesis of MW's proof of §I.6.2 (i). -/
def SpehDiscretePairHolomorphicBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier))
    (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF})
    (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (k : ℕ) : Prop :=
  ∀ j < k, ∀ (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks ((j + 1) * n) ((0 + 1) * n')
        (Nat.mul_pos j.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn'))),
    IsSpehBlock F ψ ν hn δ j (J 0) → IsSpehBlock F ψ ν hn' δ' 0 (J 1) →
    ∀ s : Fin 2 → ℂ, IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' j s →
      IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s

/-- MW §I.6.2, proof of (i), printed pp. 619–620, steps (1)–(4): at most a simple pole. Let
`δ`, `δ'`, `(ρ, t)`, `(ρ', t')` be as in `SpehDiscretePairHolomorphyStatement`, let `(J, J')` be
a pair of Speh blocks for `(δ, k)` and `(δ', 0)`, and assume
`SpehDiscretePairHolomorphicBelow … k`. If `s` satisfies `IsSpehDiscretePairPoint … k s`, then
the family `s' ↦ (1 - q^((s_0 - s_1) - (s'_0 - s'_1))) N(σ, (J, J'), s')` has a presentation
regular at `s`: there are a presentation `P₀` of `N(σ, (J, J'), ·)` and a rational family `Q`
regular at `s` with `P₀.den · Q.num = Q.den · (1 - q^(s₀ - s'₀)) · P₀.num`, `s₀ = s_0 - s_1`,
`s'₀ = s'_0 - s'_1`, as in `DiscretePairPoleStatement`. -/
def SpehDiscretePairSimplePoleStatement : Prop :=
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
    ∀ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
      (ρ : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)),
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ) →
    ∀ (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
      (ρ' : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
      (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ δ') →
    ∀ (k : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ k (J 0) →
      IsSpehBlock F ψ ν hn' δ' 0 (J 1) →
      SpehDiscretePairHolomorphicBelow.{uF, uV} F ψ ν hn hn' δ δ' Δ Δ' ρ ρ' k →
    ∀ s : Fin 2 → ℂ, IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s →
      let σ : Equiv.Perm (Fin (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn')).length) :=
        Equiv.swap 0 1
      ∃ P₀ Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ),
        IsNormalizedPresentation F ψ ν σ J P₀ ∧ Q.IsRegularAt s ∧
          ∀ s' : Fin 2 → ℂ, P₀.denAt s' • Q.num s' =
            (Q.denAt s' * (1 - RankinSelberg.spectralPoint
              F.canonicalTopologicalData.residueCardinality ((s' 0 - s' 1) - (s 0 - s 1)))) •
              P₀.num s'

/-- MW §I.6.2, proof of (i), printed pp. 620–621: the residue vanishes. With the data and
hypotheses of `SpehDiscretePairSimplePoleStatement`, let `P₀` be a presentation of
`N(σ, (J, J'), ·)` and `Q` a rational family regular at `s` with
`P₀.den · Q.num = Q.den · (1 - q^(s₀ - s'₀)) · P₀.num`. Then the value of `Q` at `s`, the
residue of `N(σ, (J, J'), ·)` at `s` along the hyperplane `s'₀ = s₀` (up to the factor
`log q`), is zero. -/
def SpehDiscretePairResidueStatement : Prop :=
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
    ∀ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
      (ρ : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)),
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ) →
    ∀ (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
      (ρ' : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
      (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ δ') →
    ∀ (k : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ k (J 0) →
      IsSpehBlock F ψ ν hn' δ' 0 (J 1) →
      SpehDiscretePairHolomorphicBelow.{uF, uV} F ψ ν hn hn' δ δ' Δ Δ' ρ ρ' k →
    ∀ s : Fin 2 → ℂ, IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s →
      let σ : Equiv.Perm (Fin (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn')).length) :=
        Equiv.swap 0 1
      ∀ P₀ Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ),
        IsNormalizedPresentation F ψ ν σ J P₀ → Q.IsRegularAt s →
        (∀ s' : Fin 2 → ℂ, P₀.denAt s' • Q.num s' =
          (Q.denAt s' * (1 - RankinSelberg.spectralPoint
            F.canonicalTopologicalData.residueCardinality ((s' 0 - s' 1) - (s 0 - s 1)))) •
            P₀.num s') →
        Q.value s = 0

/-- MW §I.6.2, proof of (i): the simplicity of the pole and the vanishing of the residue,
for every Speh block granted the lemma for the shorter ones, imply part (i) of the Lemma,
`SpehDiscretePairHolomorphyStatement`. -/
def SpehDiscretePairReductionStatement : Prop :=
  SpehDiscretePairSimplePoleStatement.{uF, uV} →
    SpehDiscretePairResidueStatement.{uF, uV} →
      SpehDiscretePairHolomorphyStatement.{uF, uV}

end Langlands.NormalizedIntertwining
