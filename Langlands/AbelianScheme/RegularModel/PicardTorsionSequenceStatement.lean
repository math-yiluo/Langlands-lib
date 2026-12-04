import Langlands.AbelianScheme.RegularModel.NumericalDataStatement
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Torsion.Basic

/-! # The Picard torsion sequence of a regular model with a multiplicity-one component -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- An additive homomorphism restricted to the subgroups killed by `h`. -/
def mapAddTorsion {G H : Type*} [AddCommGroup G] [AddCommGroup H] (h : ℕ)
    (f : G →+ H) :
    AddSubgroup.torsionBy G (h : ℤ) →+ AddSubgroup.torsionBy H (h : ℤ) where
  toFun x := ⟨f x, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero])⟩
  map_zero' := Subtype.ext f.map_zero
  map_add' x y := Subtype.ext (f.map_add x y)

/-- With a multiplicity-one component, the numerical class of a generic Picard class
is obtained by lifting to the model and taking the multidegree divided by the component
constant-field degrees. On `h`-torsion the restriction from the model is injective
and its image is the kernel of this numerical class map (Stacks Project,
Semistable Reduction, Lemmas 13.2 and 13.3). -/
def RegularModelPicardTorsionSequenceStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → IsRegularProperModel c x i →
      ∀ D : RegularModelNumericalData x, (∃ j, D.type.multiplicity j = 1) →
        ∀ h : ℕ, 0 < h →
          let restrict := (Scheme.Pic.mapHom i).toAdditive
          ∃ degree : Additive C.Pic →+ D.type.Pic,
            (∀ L : X.Pic, degree (restrict (Additive.ofMul L)) =
              Submodule.Quotient.mk (fun j ↦
                (modelComponentHom x (D.components j)).picDegree
                  (Scheme.Pic.mapHom (modelComponentι x (D.components j)) L) /
                  D.type.constantDegree j)) ∧
            Function.Injective (mapAddTorsion h restrict) ∧
            Function.Exact (mapAddTorsion h restrict) (mapAddTorsion h degree)

end Langlands.AbelianScheme
