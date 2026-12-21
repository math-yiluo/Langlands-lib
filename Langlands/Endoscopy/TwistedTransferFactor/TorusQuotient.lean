import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Rational.Characters
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme

universe u
variable {K : Type u} [Field K] {T U : CommGroupScheme (Spec (CommRingCat.of K))}

/-- The character lattice of the target is identified with the fixed characters of `T`. -/
def InvariantLatticeMap (a : T ≅ T) (f : characterLattice U →+ characterLattice T) : Prop :=
  Function.Injective f ∧ ∀ χ, (∃ ψ, f ψ = χ) ↔ a.hom ≫ χ = χ

/-- Construction of the abstract norm torus map of KS §3.2 from the invariant lattice,
including the universal property among split tori and the geometric fibers. -/
def TorusQuotientStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K]
    (T U : CommGroupScheme (Spec (CommRingCat.of K))),
    IsSplitTorus T.toGrp → IsSplitTorus U.toGrp →
    ∀ (a : T ≅ T) (f : characterLattice U →+ characterLattice T), InvariantLatticeMap a f →
    ∃! ξ : T ⟶ U, (∀ χ : characterLattice U, ξ ≫ χ = f χ) ∧
      a.hom ≫ ξ = ξ ∧
      (∀ (V : CommGroupScheme (Spec (CommRingCat.of K))), IsSplitTorus V.toGrp →
        ∀ g : T ⟶ V, a.hom ≫ g = g → ∃! j : U ⟶ V, ξ ≫ j = g) ∧
      Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom ξ)) ∧
      ∀ t, rationalPoints.map (CommGroupScheme.groupHom ξ) t = 1 ↔
        ∃ s, t = s * (rationalPoints.map (CommGroupScheme.groupHom a.hom) s)⁻¹

end Langlands.Endoscopy.TwistedTransferFactor
