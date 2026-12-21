import Langlands.Stabilization.Spectral.AdelicLabelTransfer

/-! # Uniqueness and restriction for endoscopic transfer of spectral labels -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Global

namespace Langlands.Stabilization.Spectral

/-- Compatibility of the two graphs with the auxiliary central character,
the local spherical pullback, enlargement of `V`, and almost-everywhere classes. -/
def LabelTransferLawsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left],
    (∀ [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
      {E : AdelicTwist F J} {D : AdelicTwist F G} (R : InfinitesimalRestriction E D)
      (ν' : CanonicalInfinitesimalCharacter F J E.smooth),
      (∃! ν, R.Related ν' ν) ↔ ∃ ψ : R.Q →ₐ[ℂ] ℂ, ν' = ψ.comp R.specialize) ∧
    ∀ {K : AdelicLevels F G} {K' : AdelicLevels F J} {V : Finset (FinitePlace F)}
      {U : HeckeSpectrum F G} {U' : HeckeSpectrum F J}
      {H : HeckeData F G} {H' : HeckeData F J} (T : HeckeTransfer U' H' U H),
      (∀ (c' : K'.Character V) (c : K.Character V), SphericalTransfer T c' c →
        (∀ d : K.Character V, SphericalTransfer T c' d → c = d) ∧
        ∀ v, v ∉ V → ∀ h : v ∉ T.bad, ∀ g,
          AdelicLevels.localValue c v g =
            (T.pull v h g).sum fun x b => b * AdelicLevels.localValue c' v x) ∧
      ∀ (p' : U'.Family V) (p : U.Family V), MatchesOutside T p' p →
        (∀ W : Finset (FinitePlace F), ∀ i : V ⊆ W,
          MatchesOutside T (p'.restrict i) (p.restrict i)) ∧
        ∀ (a' : U'.CA H') (a : U.CA H), p'.toClass = a'.val → p.toClass = a.val →
          T.transfer.val a' = a

end Langlands.Stabilization.Spectral
