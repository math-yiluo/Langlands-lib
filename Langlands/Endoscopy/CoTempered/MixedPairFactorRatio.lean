import Langlands.Endoscopy.CoTempered.MixedPairInputs

/-! # The ratio of the pair factors of `(hat, low)` and `(hat, tgt₀)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open GeneralLinear NormalizedIntertwining

universe u t l

/-- AGIKMS Proposition 4.5.2, proof, the comparison of the normalizing factors: in the
setting of `MixedPairRenormalizationStatement`, let `L`, `e` be the Rankin–Selberg pair
factors of the pinned pullbacks of the blocks `(hat, low)`, for the transposition of the two
blocks. Then the pinned pullbacks of `(hat, tgt₀)` have pair factors `L'`, `e'`, and the
quotient `r(w, (hat, low), s) / r(w, (hat, tgt₀), s)` of Mœglin–Waldspurger's normalizing
factors, at `s = (z, 0)`, agrees near `0`, away from `0`, with the quotient of the normalizers
at the diagonal and at the swapped mixed block. -/
def MixedPairFactorRatioStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {m : ℕ} {d : Fin (m + 1) → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    ∀ (_hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
      (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (hat : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin m => swapRep (X (k.succAbove j))))
      (low : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => diagonalA (X k)))
      (tgt₀ : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep (X k)))
      (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
      (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j)
      (L : Fin 2 → Fin 2 → Polynomial ℂ) (e : Fin 2 → Fin 2 → ℂˣ × ℤ),
    IsInversionPairFactors.{u,l} (E.asPadicField (p := p)) ψW ν
      (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))
      (TwistedGL.thetaBlocks (E.asPadicField (p := p)) (K := F.Carrier) σ hσ hc
        (BlockShape.ofPair _ _ h₁ h₂ h)
        (MixedOperators.pairBlocks.{u,l} h₁ h₂ h hat.rep low.rep)) L e →
    ∃ (L' : Fin 2 → Fin 2 → Polynomial ℂ) (e' : Fin 2 → Fin 2 → ℂˣ × ℤ),
      IsInversionPairFactors.{u,l} (E.asPadicField (p := p)) ψW ν
        (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))
        (TwistedGL.thetaBlocks (E.asPadicField (p := p)) (K := F.Carrier) σ hσ hc
          (BlockShape.ofPair _ _ h₁ h₂ h)
          (MixedOperators.pairBlocks.{u,l} h₁ h₂ h hat.rep tgt₀.rep)) L' e' ∧
      (fun z : ℂ =>
        normalizingNumerator (E.asPadicField (p := p)).canonicalTopologicalData
            (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L ![z, 0] *
          normalizingDenominator (E.asPadicField (p := p)).canonicalTopologicalData
            (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L' e' ![z, 0] /
        (normalizingDenominator (E.asPadicField (p := p)).canonicalTopologicalData
            (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L e ![z, 0] *
          normalizingNumerator (E.asPadicField (p := p)).canonicalTopologicalData
            (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L' ![z, 0])) =ᶠ[𝓝[≠] 0]
        fun z => MixedSign.normalizer lift ψ μ X k (diagonalA (X k)) z /
          MixedSign.normalizer lift ψ μ X k (swapRep (X k)) z

/-- AGIKMS Lemma 1.7.3, applied in the proof of Proposition 4.5.2: in the setting of
`MixedNormalizedStatement`, the value at `0` of the holomorphic extension of the ratio of the
normalizers at the diagonal and at the swapped mixed block is `1` or `-1`. -/
def MixedNormalizerRatioSignStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {m : ℕ} {d : Fin (m + 1) → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    ∀ (_hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ c₀ : ℂ, ExtendsAtZero (fun z => MixedSign.normalizer lift ψ μ X k (diagonalA (X k)) z /
      MixedSign.normalizer lift ψ μ X k (swapRep (X k)) z) c₀ →
    c₀ = 1 ∨ c₀ = -1

/-- The comparison of the normalizing factors and the sign of the ratio of the normalizers
give the change of normalization from `(hat, low)` to `(hat, tgt₀)` on `hat × low`. -/
def MixedPairRenormalizationReductionStatement : Prop :=
  MixedPairFactorRatioStatement.{u,t,l} → MixedNormalizerRatioSignStatement.{u} →
    MixedPairRenormalizationStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
