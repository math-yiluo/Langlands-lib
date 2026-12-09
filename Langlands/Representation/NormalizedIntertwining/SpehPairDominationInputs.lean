import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphy

/-!
# Steps of the proof of Mœglin–Waldspurger §I.6.3 (i)

Mœglin–Waldspurger (1989), §I.6.2 and §I.6.3, printed pp. 618–624, §I.5 (1), printed
p. 612, and §I.1 (4), printed p. 607. `IsSpehBlock` says that a representation is isomorphic
to the Speh block `J(δ, -k/2, k/2)` of `SpehPairDominationHolomorphyStatement`. The four
statements are the steps of MW's proof of §I.6.3 (i) that are not rank-one computations:

* `SpehBlockLeftSplitStatement`: the inclusion `J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)`
  makes `N(σ, (J, J'), ·)` holomorphic where the operators for the two pieces are (MW p. 623).
* `SpehBlockRightSplitStatement`: the same for `J(δ', a', b') ⊂ δ'[a'] × J(δ', a' + 1, b')`
  (MW p. 623).
* `SpehDiscretePairHolomorphyStatement`: MW §I.6.2, Lemma (i), for `J(δ, a, b)` and
  `δ'[b + |t - t'|]`.
* `SpehPairAdjointHolomorphyStatement`: holomorphy of the operator for the swapped pair at
  `(-s̄_1, -s̄_0)` gives holomorphy at `s`. This is the compact Hermitian form of the duality
  MW §I.1 (4) that MW use, with contragredients, on p. 624. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- `V` is isomorphic to the image of a value of `N(w, δ[k/2] ⊗ δ[k/2 - 1] ⊗ ⋯ ⊗ δ[-k/2], 0)`,
`w` the longest permutation of `k + 1` blocks of size `n`: `V` is a Speh block `J(δ, -k/2, k/2)`
as in `SpehPairDominationHolomorphyStatement` (MW §I.5 and §I.6.3). -/
def IsSpehBlock {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) (k : ℕ)
    (V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)) : Prop :=
  ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) n hn)
      Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
    letI := F.canonicalTopologicalData.topology
    Nonempty (A.range.toRepresentation.Equiv V.representation)

/-- MW §I.6.3, proof of the Lemma, printed p. 623: the inclusion
`J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)`. Let `δ`, `δ'` be irreducible unitarizable
square-integrable representations of `GL_n(F)` and `GL_{n'}(F)`, `k = k₁ + k₂ + 1`, and let
`(J, J')` be a pair of Speh blocks for `(δ, k)` and `(δ', k')`. Then there are Speh blocks
`J₁` for `(δ, k₁)` and `J₂` for `(δ, k₂)` such that, for every `s = (c, c')`, if
`N(σ, (J₁, J'), ·)` is holomorphic at `(c - (k₂ + 1)/2, c')` and `N(σ, (J₂, J'), ·)` at
`(c + (k₁ + 1)/2, c')`, then `N(σ, (J, J'), ·)` is holomorphic at `s`. With the unitary
twist `δ_c = δ[i Im c]` and the real ends `a = Re c - k/2`, `b = Re c + k/2`, the twisted
blocks are `J[c] = J(δ_c, a, b)`, `J₁[c - (k₂ + 1)/2] = J(δ_c, a, a + k₁)` and
`J₂[c + (k₁ + 1)/2] = J(δ_c, a + k₁ + 1, b)`. MW use the case `k' = 0`, with the cut at
`b' - |t - t'|`; the general case has the same proof. -/
def SpehBlockLeftSplitStatement : Prop :=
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
    ∀ (k₁ k₂ k' : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k₁ + k₂ + 1 + 1) * n) ((k' + 1) * n')
          (Nat.mul_pos (k₁ + k₂ + 1).succ_pos hn) (Nat.mul_pos k'.succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ (k₁ + k₂ + 1) (J 0) →
      IsSpehBlock F ψ ν hn' δ' k' (J 1) →
      ∃ (J₁ : Blocks.{uF, max uF uV} F.canonicalTopologicalData
          (Shahidi.twoBlocks ((k₁ + 1) * n) ((k' + 1) * n')
            (Nat.mul_pos k₁.succ_pos hn) (Nat.mul_pos k'.succ_pos hn')))
        (J₂ : Blocks.{uF, max uF uV} F.canonicalTopologicalData
          (Shahidi.twoBlocks ((k₂ + 1) * n) ((k' + 1) * n')
            (Nat.mul_pos k₂.succ_pos hn) (Nat.mul_pos k'.succ_pos hn'))),
        IsSpehBlock F ψ ν hn δ k₁ (J₁ 0) ∧ J₁ 1 = J 1 ∧
        IsSpehBlock F ψ ν hn δ k₂ (J₂ 0) ∧ J₂ 1 = J 1 ∧
        ∀ s : Fin 2 → ℂ,
          IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J₁
              ![s 0 - ((((k₂ : ℝ) + 1) / 2 : ℝ) : ℂ), s 1] →
            IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J₂
              ![s 0 + ((((k₁ : ℝ) + 1) / 2 : ℝ) : ℂ), s 1] →
            IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s

/-- MW §I.6.3, proof of the Lemma, printed p. 623: the inclusion
`J(δ', a', b') ⊂ δ'[a'] × J(δ', a' + 1, b')`. Let `δ`, `δ'` be irreducible unitarizable
square-integrable representations of `GL_n(F)` and `GL_{n'}(F)` and let `(J, J')` be a pair
of Speh blocks for `(δ, k)` and `(δ', k' + 1)`. Then there are pairs `(J, J'₁)`, `(J, J'₂)`
with `J'₁` a Speh block for `(δ', 0)` (MW's `J(δ', 0, 0) = δ'`) and `J'₂` for `(δ', k')`
such that, for every `s = (c, c')`, if `N(σ, (J, J'₁), ·)` is holomorphic at
`(c, c' - (k' + 1)/2)` and `N(σ, (J, J'₂), ·)` at `(c, c' + 1/2)`, then `N(σ, (J, J'), ·)`
is holomorphic at `s`. With `δ'_{c'} = δ'[i Im c']`, `a' = Re c' - (k' + 1)/2` and
`b' = Re c' + (k' + 1)/2`, the twisted second blocks are `J'[c'] = J(δ'_{c'}, a', b')`,
`J'₁[c' - (k' + 1)/2] = δ'_{c'}[a']` and `J'₂[c' + 1/2] = J(δ'_{c'}, a' + 1, b')`. -/
def SpehBlockRightSplitStatement : Prop :=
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
        (Shahidi.twoBlocks ((k + 1) * n) ((k' + 1 + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (k' + 1).succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ k (J 0) →
      IsSpehBlock F ψ ν hn' δ' (k' + 1) (J 1) →
      ∃ (J₁ : Blocks.{uF, max uF uV} F.canonicalTopologicalData
          (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
            (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn')))
        (J₂ : Blocks.{uF, max uF uV} F.canonicalTopologicalData
          (Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
            (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn'))),
        J₁ 0 = J 0 ∧ IsSpehBlock F ψ ν hn' δ' 0 (J₁ 1) ∧
        J₂ 0 = J 0 ∧ IsSpehBlock F ψ ν hn' δ' k' (J₂ 1) ∧
        ∀ s : Fin 2 → ℂ,
          IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J₁
              ![s 0, s 1 - ((((k' : ℝ) + 1) / 2 : ℝ) : ℂ)] →
            IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J₂
              ![s 0, s 1 + (((1 : ℝ) / 2 : ℝ) : ℂ)] →
            IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s

/-- MW §I.6.2, Lemma (i), printed p. 618, after twisting by a character `|det|^x` common to
the two blocks and by a unitary character of the second. Let `δ`, `δ'` be irreducible
unitarizable square-integrable representations with parameters `(ρ, t)` and `(ρ', t')` as in
`SpehPairDominationHolomorphyStatement`, and let `(J, J')` be a pair of Speh blocks for
`(δ, k)` and `(δ', 0)`. Let `s = (c, c')` with `ρ ⊗ |det|^(i Im(c - c')) ≅ ρ'` and
`Re c + k/2 + |t - t'| = Re c'`, i.e. `b' = b + |t - t'|`. Then `N(σ, (J, J'), ·)` is
holomorphic at `s`. -/
def SpehDiscretePairHolomorphyStatement : Prop :=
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
    ∀ s : Fin 2 → ℂ,
      let y : ℝ := (s 0 - s 1).im
      let t : ℝ := ((Δ.length : ℝ) - 1) / 2
      let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
      (∃ h : Δ'.rank = Δ.rank, letI := F.canonicalTopologicalData.topology
        Nonempty (SmoothRep.twist
          (F.canonicalTopologicalData.determinantComplexPower Δ.rank (Complex.I * (y : ℂ)))
          (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower Δ.rank
            (Complex.I * (y : ℂ))) ρ.obj ≅ h ▸ ρ'.obj)) →
      (s 0).re + (k : ℝ) / 2 + |t - t'| = (s 1).re →
      IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s

/-- Compact Hermitian form of the duality MW §I.1 (4), printed p. 607, for a pair of Speh
blocks; MW use the duality, with smooth contragredients, on p. 624. Let `δ`, `δ'` be
irreducible unitarizable square-integrable representations of `GL_n(F)` and `GL_{n'}(F)`, let
`(J, J')` be a pair of Speh blocks for `(δ, k)` and `(δ', k')`, and let `(J', J)` be the
swapped pair of the same representations. For every `s = (c, c')`, if `N(σ, (J', J), ·)` is
holomorphic at `(-c̄', -c̄)`, then `N(σ, (J, J'), ·)` is holomorphic at `s`. The centred Speh
blocks are unitary (MW §I.5 (1), printed p. 612), and for invariant inner products the
operators `N(σ, (J, J'), s)` and `N(σ, (J', J), (-c̄', -c̄))` are adjoint for the compact
pairing of the induced representations (`AdjointStatement`). -/
def SpehPairAdjointHolomorphyStatement : Prop :=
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
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn')))
      (J' : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k' + 1) * n') ((k + 1) * n)
          (Nat.mul_pos k'.succ_pos hn') (Nat.mul_pos k.succ_pos hn))),
      IsSpehBlock F ψ ν hn δ k (J 0) →
      IsSpehBlock F ψ ν hn' δ' k' (J 1) →
      J' 0 = J 1 → J' 1 = J 0 →
    ∀ s : Fin 2 → ℂ,
      IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J'
          ![-(starRingEnd ℂ) (s 1), -(starRingEnd ℂ) (s 0)] →
        IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s

end Langlands.NormalizedIntertwining
