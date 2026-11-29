import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.SimplyConnected.TypeD4CubicLeafField
import Mathlib.FieldTheory.LinearDisjoint

/-! # Quadratic quasi-splitting of a trialitarian group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A trialitarian simply connected group over a number field becomes quasi-split
in a totally imaginary quadratic subextension disjoint from the field of its
full star action. -/
def NumberFieldTrialitarianQuadraticQuasiSplitStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 4),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.D 4 (e a) (e b)) →
    (∀ a : d.Vertex, e a ≠ 1 →
      ∃ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, d.star σ a ≠ a) →
    ∃ Q : IntermediateField F (SeparableClosure F), FiniteDimensional F Q ∧ IsGalois F Q ∧
      Module.finrank F Q = 2 ∧ NumberField.IsTotallyComplex Q ∧
      Q.LinearDisjoint d.starField ∧ IsQuasiSplit ((GroupScheme.baseChange (algebraBaseMap F Q)).obj G)

end Langlands.GroupScheme
