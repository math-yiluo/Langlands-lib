import Langlands.Endoscopy.Nonstandard.PairedRootData
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation

/-! # Detecting central torsion representatives by their character values -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
open Endoscopy.Nonstandard
universe u i y

/-- Evaluate in the character half of a lattice chart. -/
def chartValue {K : Type u} [Field K] {T : CommGroupScheme (Spec (.of K))}
    {X : Type u} [AddCommGroup X] (L : X ≃ₗ[ℤ] characterLattice T)
    (p : rationalPoints T.toGrp) (x : X) : Kˣ :=
  rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm (L x)) p

/-- In a split chart, finite order values defined over the lower field and
triviality on roots are equivalent to a single central torsion presentation. -/
def CentralTorsionStatement : Prop :=
  ∀ (U K : Type u) [Field U] [Field K] [Algebra U K]
    (T : CommGroupScheme (Spec (.of K))), IsSplitTorus T.toGrp →
    ∀ (D : BasedDatum.{i,u,y}) (L : D.X ≃ₗ[ℤ] characterLattice T)
      (C : D.Y ≃ₗ[ℤ] cocharacterLattice T),
      (∀ x y, latticePairing T (L x) (C y) = D.datum.toLinearMap x y) →
      ∀ p : rationalPoints T.toGrp,
      ((∀ x, ∃ z : Uˣ, IsOfFinOrder z ∧
          chartValue L p x = Units.map (algebraMap U K).toMonoidHom z) ∧
        (∀ j, chartValue L p (D.datum.root j) = 1)) ↔
      ∃ (ζ : Uˣ) (y : D.Y), IsOfFinOrder ζ ∧
        (∀ j, ζ ^ D.datum.toLinearMap (D.datum.root j) y = 1) ∧
        p = CocharacterUniformizer.cocharacterPoints K T (C y)
          (Units.map (algebraMap U K).toMonoidHom ζ)

end Langlands.Ngo
