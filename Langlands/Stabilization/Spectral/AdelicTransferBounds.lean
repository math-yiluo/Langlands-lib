import Langlands.Stabilization.Spectral.AdelicTransferRows
import Langlands.Stabilization.Spectral.AdelicTypeLevel

/-! # Finiteness and label projections of a transfer -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w'

/-- The compact type and parameter controls give the support conditions of
X.5.3 for the assembled coefficients and identify each projected part. -/
def AdelicTransferBoundsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    {D : AdelicTwist F G} {D' : AdelicTwist F J} {K : AdelicLevels F G} {K' : AdelicLevels F J}
    {ram ram' : Finset (FinitePlace F)} {I : Type w} {I' : Type w'}
    {S' : AdelicSpectrum.{v',w'} D' K' ram' I'} {S : AdelicSpectrum.{v,w} D K ram I}
    (R : TransferRows S' S) (N' : AdelicSpectralNorms D') (N : AdelicSpectralNorms D)
    (a : I' → ℂ), S'.IsSemiFinite N' a → R.Controls N' N a → R.Coherent →
    (∀ V, ram ⊆ V → ∀ i, (S.rep i).UnramifiedOff K V → ∀ ν', R.block ν' i = R.row V ν' i) ∧
    (∀ V, ram ⊆ V → ∀ ν c i, S.part R.total V ν c i =
      ∑' ν', ∑' c', if R.center.Related ν' ν ∧ SphericalTransfer R.satake c' c then
        R.coeff V ν' c' i else 0) ∧
    (∀ V, ram ⊆ V → ∀ ν (T : TestTypes (K.displayed D V)),
      (R.incidence V ν {i | (S.rep i).TraceOnTypes (K.displayed D V).subtype T}).Finite) ∧
    (∀ i, R.total i ≠ 0 → D.IsHermitian (S.infinitesimal i)) ∧
    (∀ T : TestTypes D.K, ∃ b : ℝ, 0 < b ∧ ∀ i, R.total i ≠ 0 →
      (S.rep i).TraceOnTypes D.infiniteCompact T → N.realSize (S.infinitesimal i) ≤ b) ∧
    S.FiniteLabels N R.total ∧ S.FiniteAtLabel R.total ∧ S.FiniteAtTypes R.total

end Langlands.Stabilization.Spectral
