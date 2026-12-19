import Langlands.Endoscopy.Weighted.CentralProjection.DescentValuation
import Langlands.Endoscopy.Weighted.ToralLabel

/-! # Projection to the two induced simply connected tori -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection Module

universe u

/-- The toral element, its two components under the central isogeny, and the
identification of the character lattice of the cover. -/
structure CoverProjection (L A : BasedDatum.{0,0,0}) (K : Type u) [Field K] where
  characters : A.X ≃+ Dual ℤ (corootLattice L)
  value : L.X →+ K
  center : CenterTangent L K
  derived : CoverTangent L K
  splits : Splits (centralPull L) value center derived

variable {L H G A B : BasedDatum.{0,0,0}} {K : Type u} [Field K]

/-- The component off the center, in the coordinates of the cover. -/
def CoverProjection.point (x : CoverProjection L A K) : ToralPoint A K :=
  (x.derived.comp x.characters.toAddMonoidHom).toIntLinearMap

/-- Restriction to the simply connected torus in the coordinates of `A`. -/
def coverRestriction (L A : BasedDatum.{0,0,0})
    (e : A.X ≃+ Dual ℤ (corootLattice L)) (χ : L.X) : A.X :=
  e.symm (centralPull L χ).2

/-- The barred torus times the extra connected center maps into the first torus.
Its pullback respects the centers and on derived tori is inverse to the paired
isogeny in rational coordinates. -/
structure ProjectionSquare (G : BasedDatum.{0,0,0}) (ψ : Isogeny A B)
    (e₁ : A.X ≃+ Dual ℤ (corootLattice L)) (e₂ : B.X ≃+ Dual ℤ (corootLattice H))
    (φ : L.X →+ H.X × Dual ℤ (centralLattice G)) : Prop where
  centers : ∀ χ, (centralPull L χ).1 = 0 →
    (centralPull H (φ χ).1).1 = 0 ∧ (φ χ).2 = 0
  restriction : ∀ χ,
    ψ.pull (ratMap B.X (coverRestriction H B e₂ (φ χ).1)) =
      ratMap A.X (coverRestriction L A e₁ χ)

/-- Compare the two projections at the ambient toral arguments of descent.
Only the first central pullback needs a common denominator here. -/
def ProjectedToralPairStatement : Prop :=
  ∀ {L H G A B : BasedDatum.{0,0,0}} {K : Type u} [Field K] [CharZero K]
    (ψ : Isogeny A B) (h : ToralUnits ψ K)
    (x : CoverProjection L A K) (y : CoverProjection H B K)
    (φ : L.X →+ H.X × Dual ℤ (centralLattice G)) (z : CenterTangent G K),
    ProjectionSquare G ψ x.characters y.characters φ →
    (∃ n : ℕ, n ≠ 0 ∧ ∀ χ : Dual ℤ (centralLattice L) × Dual ℤ (corootLattice L),
      n • χ ∈ (centralPull L).range) →
    x.value = (y.value.coprod z).comp φ →
    toralTransport ψ K h x.point = y.point

end Langlands.Endoscopy.Weighted
