import Langlands.AbelianScheme.RegularModel.NumericalDataStatement
import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundStatement

/-! # Genus bounds for the reduced closed fibre of a pointed minimal model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- In a regular proper model of a pointed smooth proper curve with minimal numerical
type of the generic genus, the reduced special fibre has first cohomology dimension
at most the generic genus and at least the sum of the cycle rank and the geometric
genus. When both bounds are sharp, the closed fibre is geometrically reduced and
its reduced components are smooth. -/
def RegularModelClosedFibreGenusBoundsStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → ∀ hx : IsRegularProperModel c x i,
      (∃ s : Spec (.of K) ⟶ C, s ≫ c = 𝟙 _) →
      ∀ D : RegularModelNumericalData x, D.type.HasGenus (c.genus : ℤ) → D.type.IsMinimal →
        let k := IsLocalRing.ResidueField R
        let Y := modelClosedFibre x
        let p := modelClosedFibreHom x
        let r := Y.nilradical.subschemeι ≫ p
        letI : Y.nilradical.subscheme.Over (Spec (.of k)) := ⟨r⟩
        letI : IsProper r := by
          let : IsProper x := hx.2.1
          exact (inferInstance : IsProper (Y.nilradical.subschemeι ≫ p))
        let h := Scheme.arithmeticGenus k Y.nilradical.subscheme
        let q := curveGeometricGenus r
        topologicalKrullDim Y = 1 ∧ topologicalKrullDim Y.nilradical.subscheme = 1 ∧
          GeometricallyConnected p ∧
          h ≤ c.genus ∧ D.type.topologicalGenus + q ≤ h ∧
          (h = c.genus → D.type.topologicalGenus + q = h →
            GeometricallyReduced p ∧ ∀ j, Smooth (modelComponentHom x (D.components j)))

end Langlands.AbelianScheme
