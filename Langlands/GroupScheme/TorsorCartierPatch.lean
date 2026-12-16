import Langlands.GroupScheme.TorsorPatch
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible

/-! # Beauville–Laszlo patches along effective Cartier divisors -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.FppfTorsor

/-- An effective Cartier divisor on the base with complement `U` and an affine
neighbourhood `D` inducing an isomorphism over the divisor and preserving its
Cartier property. The specified overlap `K` is the complement on `D`. -/
structure IsCartierPatch {S : Scheme.{u}} (I : S.IdealSheafData)
    {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D) : Prop where
  cartier : I.IsInvertible
  openImmersion : IsOpenImmersion U.hom
  complement : letI := openImmersion
               U.hom.opensRange = I.support.compl
  affine : IsAffineHom D.hom
  pullback_cartier : (I.comap D.hom).IsInvertible
  over_divisor : IsIso (Limits.pullback.snd D.hom I.subschemeι)
  overlap : IsPullback i.left j.left U.hom D.hom

/-- Gluing fppf torsors under flat affine groups locally of finite presentation
along a Beauville–Laszlo square with a regular local equation on both sides. -/
def CartierPatchingStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (I : S.IdealSheafData)
    {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D),
    IsCartierPatch I i j → (restrictPatch G i j).IsEquivalence

end Langlands.GroupScheme.FppfTorsor
