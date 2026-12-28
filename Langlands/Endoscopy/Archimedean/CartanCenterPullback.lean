import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Pullback of enveloping centers along affine parameter maps -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
open Langlands.Algebra.HarishChandra Langlands.RealReductive

universe u v

/-- The enveloping center at a complex Lie algebra. -/
abbrev SpectralCenter (L : Type u) [LieRing L] [LieAlgebra ℂ L] :=
  Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

namespace CartanPullback

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {D : Type v} [LieRing D] [LieAlgebra ℂ D]
  {H : LieSubalgebra ℂ L} {K : LieSubalgebra ℂ D}

/-- Each auxiliary Weyl orbit maps inside one ordinary Weyl orbit. -/
def RespectsOrbits (A : H →ₗ[ℂ] K) (b : H →ₗ[ℂ] ℂ) : Prop :=
  ∀ (Λ : K →ₗ[ℂ] ℂ) (s : absoluteWeylGroup K), ∃ t : absoluteWeylGroup H,
    t.val (Λ.comp A + b) = (s.val Λ).comp A + b

/-- The effect of the center map on infinitesimal characters. -/
def Realizes (A : H →ₗ[ℂ] K) (b : H →ₗ[ℂ] ℂ)
    (r : SpectralCenter L →ₐ[ℂ] SpectralCenter D) : Prop :=
  ∀ (Λ : K →ₗ[ℂ] ℂ) (χ : SpectralCenter D →ₐ[ℂ] ℂ), IsHarishChandraParameter K Λ χ →
    IsHarishChandraParameter H (Λ.comp A + b) (χ.comp r)

end CartanPullback

/-- An affine map on parameters comes from a unique map on enveloping centers
exactly when it respects Weyl orbits. -/
def CartanCenterPullbackStatement : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {D : Type v} [LieRing D] [LieAlgebra ℂ D] [FiniteDimensional ℂ D]
    (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ D), IsSplitCartan H → IsSplitCartan K →
    ∀ (A : H →ₗ[ℂ] K) (b : H →ₗ[ℂ] ℂ), CartanPullback.RespectsOrbits A b ↔
      ∃! r, CartanPullback.Realizes A b r

end Langlands.Endoscopy.Archimedean
