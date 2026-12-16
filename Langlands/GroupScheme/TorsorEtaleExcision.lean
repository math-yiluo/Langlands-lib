import Langlands.GroupScheme.TorsorPatch
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Patching torsors along an elementary Nisnevich square -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.FppfTorsor

/-- Torsor excision for an open subgroup of an affine group along an open immersion
and an étale neighbourhood inducing an isomorphism over the reduced closed complement. -/
def EtaleExcisionStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) {H : GroupScheme S} (ι : G ⟶ H)
    [IsOpenImmersion ι.hom.hom.left] [IsAffineHom H.X.hom]
    {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)
    [IsOpenImmersion U.hom] [Etale D.hom],
    IsPullback i.left j.left U.hom D.hom →
    IsIso (Limits.pullback.snd D.hom
      (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι) →
    (restrictPatch G i j).IsEquivalence

end Langlands.GroupScheme.FppfTorsor
