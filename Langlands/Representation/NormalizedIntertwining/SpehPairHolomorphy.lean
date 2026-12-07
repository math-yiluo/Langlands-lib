import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Shahidi.TwoBlocks
import Langlands.Representation.Classification.Segments
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.Unitary.Basic

/-!
# Holomorphy of the normalized intertwining operator for two Speh blocks

Mœglin–Waldspurger (1989), §I.6.3, Lemma (i), (ii), p. 622. Let `δ`, `δ'` be irreducible
square-integrable representations with parameters `(ρ, t)`, `(ρ', t')`, let `J`, `J'` be the
images `J(δ, -k/2, k/2)`, `J(δ', -k'/2, k'/2)` of the normalized operators of the longest
permutation, and `s = (c, c')`, so that `I(Π, s) = J[c] × J'[c']` with
`J[c] = J(δ, c - k/2, c + k/2)`. Put `a = Re c - k/2`, `b = Re c + k/2` and likewise `a'`,
`b'`. `SpehPairDominationHolomorphyStatement` is (i): if `b ≥ b' - |t - t'|` or
`a ≥ a' - |t - t'|`, then `N(σ, Π, ·)` is holomorphic at `s`. `UnlinkedSpehPairStatement` is
(ii): if the triples are not linked, then `I(Π, s)` is irreducible and `N(σ, Π, ·)`,
`N(σ, σΠ, ·)` are holomorphic at `s`, `σs`. MW state the lemma at `s = 0` with real
`a, b, a', b'`; the form here is the same lemma after unitary twists of `δ` and `δ'`. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.6.3, Lemma (i). Let `δ`, `δ'` be irreducible unitarizable square-integrable
representations of `GL_n(F)` and `GL_{n'}(F)`, with parameters `(ρ, t)` and `(ρ', t')` in the
sense of MW §I.3: `δ` is the irreducible head of the segment `Δ = [ρ ν^(-t), ρ ν^t]` of length
`2t + 1`, with `ρ` a unitarizable supercuspidal representation, and likewise for `δ'`. Let
`J` be isomorphic to the image of a value of
`N(w, δ[k/2] ⊗ δ[k/2 - 1] ⊗ ⋯ ⊗ δ[-k/2], 0)`, `w` the longest permutation of `k + 1` blocks,
and `J'` likewise for `(δ', k')`. Let `Π = (J, J')`, `σ` the transposition of the two blocks,
`s = (c, c') ∈ ℂ²`, `a = Re c - k/2`, `b = Re c + k/2`, `a' = Re c' - k'/2`,
`b' = Re c' + k'/2`. If `b ≥ b' - |t - t'|` or `a ≥ a' - |t - t'|`, then `N(σ, Π, ·)` is
holomorphic at `s`. -/
def SpehPairDominationHolomorphyStatement : Prop :=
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
      let t : ℝ := ((Δ.length : ℝ) - 1) / 2
      let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
      let a : ℝ := (s 0).re - (k : ℝ) / 2
      let b : ℝ := (s 0).re + (k : ℝ) / 2
      let a' : ℝ := (s 1).re - (k' : ℝ) / 2
      let b' : ℝ := (s 1).re + (k' : ℝ) / 2
      (b' - |t - t'| ≤ b ∨ a' - |t - t'| ≤ a) → IsNormalizedHolomorphicAt F ψ ν σ J s

/-- MW §I.6.3, Lemma (ii). With `δ`, `δ'`, `(ρ, t)`, `(ρ', t')`, `J`, `J'`, `Π = (J, J')`,
`σ`, `s = (c, c')` and `a, b, a', b'` as in `SpehPairDominationHolomorphyStatement`, the
triples are *linked* when (1) `ρ ⊗ |det|^(i Im(c - c')) ≅ ρ'`, (2) `a - a' - (t - t') ∈ ℤ`,
and (3) either (i) `b > b' + |t - t'|`, `a > a' + |t - t'|` and `a - b' ≤ 1 + t + t'`, or
(ii) `b' > b + |t - t'|`, `a' > a + |t - t'|` and `a' - b ≤ 1 + t + t'`. If they are not
linked, then the induced representation `I(Π, s) = J[c] × J'[c']` is irreducible,
`N(σ, Π, ·)` is holomorphic at `s`, and `N(σ, σΠ, ·)` is holomorphic at `σs = (c', c)`. -/
def UnlinkedSpehPairStatement : Prop :=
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
      let y : ℝ := (s 0 - s 1).im
      let t : ℝ := ((Δ.length : ℝ) - 1) / 2
      let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
      let a : ℝ := (s 0).re - (k : ℝ) / 2
      let b : ℝ := (s 0).re + (k : ℝ) / 2
      let a' : ℝ := (s 1).re - (k' : ℝ) / 2
      let b' : ℝ := (s 1).re + (k' : ℝ) / 2
      let linked : Prop :=
        (∃ h : Δ'.rank = Δ.rank, letI := F.canonicalTopologicalData.topology
          Nonempty (SmoothRep.twist
            (F.canonicalTopologicalData.determinantComplexPower Δ.rank (Complex.I * (y : ℂ)))
            (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower Δ.rank
              (Complex.I * (y : ℂ))) ρ.obj ≅ h ▸ ρ'.obj)) ∧
        (∃ z : ℤ, a - a' - (t - t') = z) ∧
        ((b' + |t - t'| < b ∧ a' + |t - t'| < a ∧ a - b' ≤ 1 + t + t') ∨
          (b + |t - t'| < b' ∧ a + |t - t'| < a' ∧ a' - b ≤ 1 + t + t'))
      ¬ linked →
        (letI := F.canonicalTopologicalData.topology;
          Representation.IsIrreducible (induced F.canonicalTopologicalData _ J s).representation) ∧
        IsNormalizedHolomorphicAt F ψ ν σ J s ∧
        IsNormalizedHolomorphicAt F ψ ν (B := permutedShape S σ) σ (permutedBlocks σ J)
          (permutedParameter σ s)

end Langlands.NormalizedIntertwining
