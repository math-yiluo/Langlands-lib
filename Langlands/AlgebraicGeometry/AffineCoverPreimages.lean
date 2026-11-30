import Langlands.AlgebraicGeometry.AffineCechDeRham

/-! # Preimages of the charts of an affine open cover -/

noncomputable section

universe u

open AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

/-- The family of preimages, under a morphism of schemes, of the chart opens
of an affine open cover of the target. -/
abbrev coverPreimages {P Z : Scheme.{u}} (a : P ⟶ Z) (W : Scheme.AffineOpenCover.{u} Z) :
    W.I₀ → P.Opens :=
  fun i => a ⁻¹ᵁ coverOpens W i

end Langlands.AlgebraicGeometry.AffineCechDeRham
