import Langlands.Endoscopy.CoTempered.MixedPairTwisted
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Group.GL.OneBlockShape

/-! # Change of normalization for the split middle block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining _root_.Polynomial

universe u t l

namespace MixedOperators

/-- The quotient of the refined normalizer by the reference normalizer is represented
by a quotient of regular functions which are both nonzero at `s`. The cleared equality
is imposed on an open set where the refined normalizing numerator does not vanish. -/
def IsRefinementUnit {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (D : BlockShape N) (S : BlockRefinement D) (w : Equiv.Perm (Fin D.length))
    (ρ : NormalizedIntertwining.Blocks.{u,max u l} F.canonicalTopologicalData D)
    (δ : ∀ i, NormalizedIntertwining.Blocks.{u,max u l} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (s : Fin D.length → ℂ) : Prop :=
  let T := F.canonicalTopologicalData
  let τ := refinedPermutation D S w
  let t := refinedParameter D S v
  ∀ L' e', IsInversionPairFactors.{u,l} F ψ ν τ (Parabolic.flattenedSmoothFamily F T D S δ) L' e' →
    ∃ L e, IsInversionPairFactors.{u,l} F ψ ν w ρ L e ∧
    ∃ a b : RegularFunction T (Fin D.length), regularEval T a s ≠ 0 ∧ regularEval T b s ≠ 0 ∧
    ∃ U : Set (Fin D.length → ℂ), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U,
      normalizingNumerator T τ L' (t q) ≠ 0 ∧
      regularEval T a q * normalizingNumerator T w L q * normalizingDenominator T τ L' e' (t q) =
        regularEval T b q * normalizingNumerator T τ L' (t q) * normalizingDenominator T w L e q

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {N a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (hr : 0 < r) (h₀ : r + r = b)

/-- Split the first block of the reversed pair into two equal blocks. -/
abbrev middleRefinement : BlockRefinement (BlockShape.ofPair a b ha hb h).reverse :=
  Fin.cases (BlockShape.ofPair r r hr hr h₀)
    (Fin.cases (CuspidalSupport.LeviAdmissibility.oneBlock a ha) finZeroElim)

/-- The two copies of the base row followed by the complementary row. -/
abbrev middleBlocks (P : MixedSign.Space.{u,max u l} F E a)
    (R : MixedSign.Space.{u,max u l} F E r) :
    ∀ i, NormalizedIntertwining.Blocks.{u,max u l} (fieldData F E) (middleRefinement ha hb h hr h₀ i) :=
  Fin.cases (pairBlocks.{u,l} hr hr h₀ R R) (Fin.cases (fun _ => P) finZeroElim)

/-- The inner shifts of the middle induction, with zero on the complementary row. -/
abbrev middleShifts : ∀ i, Fin (middleRefinement ha hb h hr h₀ i).length → ℝ :=
  Fin.cases ![-(1 / 2), 1 / 2] (Fin.cases (fun _ => 0) finZeroElim)

end
end MixedOperators

/-- AGIKMS Proposition 4.5.2, proof, the scalar comparison using Lemma 1.7.3.
After the pinned pullback, the two shifted pair normalizers divided by the
normalizer for the reference pair give a unit at the origin. -/
def MixedMiddleFactorsStatement : Prop :=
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
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
      (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (hat : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin m => swapRep (X (k.succAbove j))))
      (tgt₀ : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep (X k)))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
      (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j)
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k),
    MixedOperators.IsRefinementUnit.{u,l} (E.asPadicField (p := p)) ψW ν
      (BlockShape.ofPair _ _ h₁ h₂ h).reverse (MixedOperators.middleRefinement h₁ h₂ h h₃ h₀)
      (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))
      (TwistedGL.thetaBlocks (E.asPadicField (p := p)) (K := F.Carrier) σ hσ hc
        (BlockShape.ofPair _ _ h₁ h₂ h) (MixedOperators.pairBlocks.{u,l} h₁ h₂ h hat.rep tgt₀.rep))
      (MixedOperators.middleBlocks.{u,l} h₁ h₂ h h₃ h₀ hat.rep base.rep)
      (MixedOperators.middleShifts h₁ h₂ h h₃ h₀) 0

end Langlands.Endoscopy.CoTempered
