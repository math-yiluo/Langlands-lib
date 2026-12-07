import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Shahidi.TwoBlocks
import Langlands.Representation.Classification.Segments
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.Unitary.Basic

/-!
# Poles of the normalized intertwining operator of two square-integrable blocks

Mœglin–Waldspurger (1989), §I.4, Lemma (i), p. 611 (the p-adic case). Let `δ`, `δ'` be
irreducible square-integrable representations with parameters `(ρ, t)`, `(ρ', t')` (§I.3,
p. 610) and `s₀ = s_1 - s_2`. The operator `N(σ, δ ⊗ δ', ·)` of the transposition `σ` has a
pole at `s` exactly when `ρ ⊗ |det|^(i Im s₀) ≅ ρ'`, `Re s₀ ≡ t + t' mod ℤ` and
`-(1 + t + t') ≤ Re s₀ < -|t - t'|`, and these poles are simple. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.4, Lemma (i), p-adic case. Let `π = (δ, δ')` be irreducible unitarizable
square-integrable representations of `GL_n(F)` and `GL_{n'}(F)`, with parameters `(ρ, t)` and
`(ρ', t')` in the sense of MW §I.3: `δ` is the irreducible head of the segment
`Δ = [ρ ν^(-t), ρ ν^t]` of length `2t + 1`, with `ρ` a unitarizable supercuspidal
representation, and likewise for `δ'`. Let `σ` be the transposition of the two blocks,
`s ∈ ℂ²`, `s₀ = s_0 - s_1`, and let `P(s)` be the conjunction of
(a) `ρ ⊗ |det|^(i Im s₀) ≅ ρ'` and (b) `Re s₀ - (t + t') ∈ ℤ` and
`-(1 + t + t') ≤ Re s₀ < -|t - t'|`. If `P(s)` fails, `N(σ, π, ·)` is holomorphic at `s`.
If `P(s)` holds, `N(σ, π, ·)` is not holomorphic at `s`, and the pole is simple: the family
`s' ↦ (1 - q^(s₀ - s'₀)) N(σ, π, s')`, `s'₀ = s'_0 - s'_1`, has a presentation that is
regular at `s`. -/
def DiscretePairPoleStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn')),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation) →
    ∀ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
      (ρ : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)),
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ π 0) →
    ∀ (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
      (ρ' : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
      (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ π 1) →
    ∀ s : Fin 2 → ℂ,
      let σ : Equiv.Perm (Fin (Shahidi.twoBlocks n n' hn hn').length) := Equiv.swap 0 1
      let s₀ : ℂ := s 0 - s 1
      let t : ℝ := ((Δ.length : ℝ) - 1) / 2
      let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
      let P : Prop :=
        (∃ h : Δ'.rank = Δ.rank, letI := F.canonicalTopologicalData.topology
          Nonempty (SmoothRep.twist
            (F.canonicalTopologicalData.determinantComplexPower Δ.rank
              (Complex.I * (s₀.im : ℂ)))
            (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower Δ.rank
              (Complex.I * (s₀.im : ℂ))) ρ.obj ≅ h ▸ ρ'.obj)) ∧
        (∃ z : ℤ, s₀.re - (t + t') = z) ∧ -(1 + t + t') ≤ s₀.re ∧ s₀.re < -|t - t'|
      (¬ P → IsNormalizedHolomorphicAt F ψ ν σ π s) ∧
      (P → ¬ IsNormalizedHolomorphicAt F ψ ν σ π s ∧
        ∃ P₀ Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
          IsNormalizedPresentation F ψ ν σ π P₀ ∧ Q.IsRegularAt s ∧
            ∀ s' : Fin 2 → ℂ, P₀.denAt s' • Q.num s' =
              (Q.denAt s' * (1 - RankinSelberg.spectralPoint
                F.canonicalTopologicalData.residueCardinality ((s' 0 - s' 1) - s₀))) •
                P₀.num s')

end Langlands.NormalizedIntertwining
