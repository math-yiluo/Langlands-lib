import Langlands.Endoscopy.Cover.FactorNormalization
import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements

/-! # The classical prime factor with discriminant-normalized orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Endoscopy.TransferFactor
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
universe u

/-- The four-term product at a choice for the inverse datum, extended by zero
when the ambient point is not strongly regular or there is no choice. -/
def classicalPrime {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {aL : W → ComplexGL L.n} (D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F)) : ℂ :=
  if h : IsStronglyRegularPoint F K γG ∧
      ∃ c, IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH γH γG c then
    pinnedWithoutIV D' q a₀ d pair s₀ sH γG h.2.choose
  else 0

/-- Choice independence and nonvanishing of the four-term prime factor.
The trivial absolute value realizes omission of the discriminant in the
five-term formula. Any absolute value restores its own discriminant ratio. -/
def ClassicalPrimeStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' → TransferFactor.Weil.IsQuasiSplitTransferData D' q a₀ d dG dH ℓ pair art jH s₀ sH →
    let f := classicalPrime D' q a₀ d dG dH ℓ pair art jH s₀ sH
    (∀ ε, IsWhittakerNormalizedPrime D q a₀ d dG dH ℓ pair art jH s₀ sH AbsoluteValue.trivial
      D' ε (fun γH γG => ε * f γH γG)) ∧
    ∀ γH γG,
      let ok := IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH γH γG
      (f γH γG ≠ 0 ↔ IsStronglyRegularPoint F K γG ∧ ∃ c, ok c) ∧
      ∀ c, IsStronglyRegularPoint F K γG → ok c →
        f γH γG = pinnedWithoutIV D' q a₀ d pair s₀ sH γG c ∧
        choiceDeltaIV AbsoluteValue.trivial c = 1 ∧
        ∀ v : AbsoluteValue F ℝ, choiceDeltaIV v c ≠ 0 ∧
          (∀ c', ok c' → choiceDeltaIV v c' = choiceDeltaIV v c) ∧
          deltaZero D' q a₀ d pair s₀ sH v γG c = f γH γG * choiceDeltaIV v c ∧
          ∀ ε Δ, IsWhittakerNormalizedPrime D q a₀ d dG dH ℓ pair art jH s₀ sH v D' ε Δ →
            Δ γH γG = ε * f γH γG * choiceDeltaIV v c

end Langlands.Endoscopy.Cover
