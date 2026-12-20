import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.GaloisCocycle

/-! # Central representatives modulo the connected twisted centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v

/-- The part of the center fixed by a twisted action. -/
def twistCenter {H : Type v} [Group H] (τ : H →* H) : Subgroup H :=
  Subgroup.center H ⊓ τ.eqLocus (MonoidHom.id H)

/-- The geometric subgroup `I_η = Z_M^θ M_η`, with `τ` induced by `η`
and `N` the image of the connected centralizer. -/
def twistIsotropy {H : Type v} [Group H] (τ : H →* H) (N : Subgroup H) : Subgroup H :=
  twistCenter τ ⊔ N

/-- Every component of `I_η` has a central lift of order prime to `p`. -/
def TwistCentralLiftsStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (α : Aut G) (p m : ℕ), p.Prime → 0 < m → p.Coprime m → α ^ m = 1 →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsConnectedFixed α i →
    let A := CommAlgCat.of F (SeparableClosure F)
    let N := (D.affinePointsTarget i A).range
    let τ := G.affinePointsTarget α.asIso.hom A
    let I := twistIsotropy τ N
    Finite (I ⧸ N.subgroupOf I) ∧
      ∀ a ∈ I, ∃ z ∈ twistCenter τ, (∃ r : ℕ, 0 < r ∧ p.Coprime r ∧ z ^ r = 1) ∧ z⁻¹ * a ∈ N

end Langlands.Endoscopy.Weighted
