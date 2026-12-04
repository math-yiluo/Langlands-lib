import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundStatement
import Mathlib.FieldTheory.Separable
import WeilConjectures.AlgebraicGeometry.GlobalSectionsProper
import WeilConjectures.Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Additivity and sharp comparison for geometric genus -/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped BigOperators

namespace Langlands.AbelianScheme

/-- The geometric genus is additive over the reduced irreducible components.
For an integral curve it is bounded by the first structure-sheaf cohomology
dimension. Inseparable constants make the inequality strict in positive
arithmetic genus. With separable constants and a regular rational point over
the constants, equality implies smoothness. -/
def CurveGeometricGenusComponentsStatement : Prop :=
  (∀ (k : Type u) [Field k] (Y : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p] [IsReduced Y]
      (n : ℕ) (e : Fin n ≃ ↥(irreducibleComponents Y))
      (C : Fin n → Scheme.{u}) (f : ∀ j, C j ⟶ Y)
      (hf : ∀ j, IsClosedImmersion (f j)) (hC : ∀ j, IsIntegral (C j)),
      (∀ j, topologicalKrullDim (C j) = 1) →
      (∀ j, Set.range (f j) = (e j).1) →
      curveGeometricGenus p = ∑ j, (by
        let : IsClosedImmersion (f j) := hf j
        exact curveGeometricGenus (f j ≫ p))) ∧
  (∀ (k : Type u) [Field k] (C : Scheme.{u}) (p : C ⟶ Spec (.of k))
      [IsProper p] [IsIntegral C], topologicalKrullDim C = 1 →
      let : C.Over (Spec (.of k)) := ⟨p⟩
      let : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
      let κ := Γ(C, ⊤)
      let : Field κ := (Scheme.isField_globalSections_of_universallyClosed (k := k) (X := C)).toField
      let : Algebra k κ := p.ΓAlgebra
      let h := Scheme.arithmeticGenus k C
      let g := curveGeometricGenus p
      g ≤ h ∧ (¬Algebra.IsSeparable k κ → 0 < h → g < h) ∧
        (g = h → Algebra.IsSeparable k κ →
          (∃ z : Spec κ ⟶ C, z ≫ C.toSpecΓ = 𝟙 _ ∧
            IsRegularLocalRing (C.presheaf.stalk (z (IsLocalRing.closedPoint κ)))) → Smooth p))

end Langlands.AbelianScheme
