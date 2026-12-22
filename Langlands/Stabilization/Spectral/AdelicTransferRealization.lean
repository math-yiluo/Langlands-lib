import Langlands.Stabilization.Spectral.AdelicTransferBounds
import Langlands.Stabilization.Spectral.AdelicTransferTrace

/-! # Realization of a transferred trace by a semi-finite representation -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w'

/-- Local spectral transfer on single source parts, with the type, parameter
and spherical compatibility hypotheses, suffices for the adelic trace identity. -/
def AdelicTransferRealizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    {D : AdelicTwist F G} {D' : AdelicTwist F J} {K : AdelicLevels F G} {K' : AdelicLevels F J}
    {ram ram' : Finset (FinitePlace F)} {I : Type w} {I' : Type w'}
    {S' : AdelicSpectrum.{v',w'} D' K' ram' I'} {S : AdelicSpectrum.{v,w} D K ram I}
    {A : D'.Stability} (M : TransferTests D K S' A) (R : TransferRows S' S)
    (N' : AdelicSpectralNorms D') (N : AdelicSpectralNorms D) (a : I' → ℂ),
    S'.IsStableSemiFinite A N' a → R.Controls N' N a → R.Coherent →
    (∀ V, ram ⊆ V → ∀ f g, M.IsMatch V f g → ∀ ν' c',
      (∑' i, R.coeff V ν' c' i * (S.rep i).character f) = S'.trace (S'.part a V ν' c') g) →
    S.IsSemiFinite N R.total ∧ S.trace R.total = M.transfer a ∧
    ∀ V, ram ⊆ V → ∀ f g, M.IsMatch V f g → ∀ ν,
      S.traceAt R.total ν f = (∑' ν' : R.dest ⁻¹' {ν}, S'.traceAt a ν'.val g) ∧
      ∀ c : K.Character V, S.trace (S.part R.total V ν c) f =
        ∑' ν' : R.dest ⁻¹' {ν}, ∑' c' : K'.Character V,
          if SphericalTransfer R.satake c' c then S'.trace (S'.part a V ν'.val c') g else 0

end Langlands.Stabilization.Spectral
