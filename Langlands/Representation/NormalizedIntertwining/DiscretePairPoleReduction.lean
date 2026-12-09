import Langlands.Representation.NormalizedIntertwining.DiscretePairPoles
import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage

/-!
# Reduction of Mœglin–Waldspurger §I.4 (i) to the simplicity of its poles

Mœglin–Waldspurger (1989), §I.4, Lemma (i) and its proof, printed pp. 611–612 (the p-adic
case). `DiscretePairPoleStatement` (module `DiscretePairPoles`) locates the poles of the
normalized operator `N(σ, δ ⊗ δ', ·)` of two square-integrable blocks and says that they are
simple. `DiscretePairSimplePoleStatement` is the simplicity part alone: at a point `s` where
the pole condition `P(s)` holds, the family `s' ↦ (1 - q^(s₀ - s'₀)) N(σ, δ ⊗ δ', s')` has a
presentation regular at `s`. `DiscretePairPoleReductionStatement` says that the normalized
cocycle relation (`NormalizedCocycleStatement`), the holomorphy of normalized operators for
tempered blocks (`TemperedHolomorphyStatement`), the description of the Langlands quotient as
the image of the longest operator (`LanglandsQuotientImageStatement`) and
`DiscretePairSimplePoleStatement` imply `DiscretePairPoleStatement`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.4, Lemma (i), p-adic case: "ces pôles sont simples" (the sentence closing part (i),
printed p. 611; proved on printed p. 612). The data
`π = (δ, δ')`, `(Δ, ρ)`, `(Δ', ρ')`, `σ`, `s`, `s₀`, `t`, `t'` and the pole condition `P(s)`
are those of `DiscretePairPoleStatement`. If `P(s)` holds, the family
`s' ↦ (1 - q^(s₀ - s'₀)) N(σ, π, s')`, `s'₀ = s'_0 - s'_1`, has a presentation that is regular
at `s`. -/
def DiscretePairSimplePoleStatement : Prop :=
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
      P → ∃ P₀ Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
          IsNormalizedPresentation F ψ ν σ π P₀ ∧ Q.IsRegularAt s ∧
            ∀ s' : Fin 2 → ℂ, P₀.denAt s' • Q.num s' =
              (Q.denAt s' * (1 - RankinSelberg.spectralPoint
                F.canonicalTopologicalData.residueCardinality ((s' 0 - s' 1) - s₀))) •
                P₀.num s'

/-- MW §I.4, Lemma (i), p-adic case, printed pp. 611–612, reduced to the simplicity of the
poles. The normalized cocycle relation, the holomorphy and nonvanishing of normalized
operators for tempered blocks on the closed positive chamber, the description of the
Langlands quotient as the image of the normalized operator of the longest permutation, and
`DiscretePairSimplePoleStatement` together imply `DiscretePairPoleStatement`. All five
statements are at the universe levels `uF`, `uV`. -/
def DiscretePairPoleReductionStatement : Prop :=
  NormalizedCocycleStatement.{uF, uV} →
  TemperedHolomorphyStatement.{uF, uV} →
  LanglandsQuotientImageStatement.{uF, uV} →
  DiscretePairSimplePoleStatement.{uF, uV} →
    DiscretePairPoleStatement.{uF, uV}

end Langlands.NormalizedIntertwining
