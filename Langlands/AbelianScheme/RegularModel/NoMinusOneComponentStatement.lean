import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import WeilConjectures.AlgebraicGeometry.Curve
import WeilConjectures.AlgebraicGeometry.Modules.Dual
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module

/-! # Numerical exclusion of exceptional curves in a minimal regular model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

/-- In a relatively minimal regular proper curve model, an integral vertical
effective Cartier curve of genus zero cannot have self-intersection equal
to the negative of its constant-field degree. This is the numerical exclusion
of exceptional curves of the first kind from Stacks Project, Semistable Reduction,
Lemmas 8.5 and 11.5. -/
def MinimalRegularModelNoMinusOneComponentStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → IsMinimalRegularModel c x i →
      ∀ {E : Scheme.{u}} (j : E ⟶ X) (p : E ⟶ Spec (.of (IsLocalRing.ResidueField R))),
        IsIntegral E → IsClosedImmersion j → j.ker.IsInvertible →
        p ≫ Spec.algebraMap R (IsLocalRing.ResidueField R) = j ≫ x →
        topologicalKrullDim E = 1 →
          let k := IsLocalRing.ResidueField R
          let : E.Over (Spec (.of k)) := ⟨p⟩
          let : Algebra k Γ(E, ⊤) := p.ΓAlgebra
          Scheme.arithmeticGenus k E = 0 →
            ((Scheme.Modules.pullback j).obj j.ker.toModulesᵛ).degree k ≠
              -(Module.finrank k Γ(E, ⊤) : ℤ)

end Langlands.AbelianScheme
