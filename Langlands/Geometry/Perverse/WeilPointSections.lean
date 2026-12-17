import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.CohomologyExact
import WeilConjectures.WeilSheaf.GeometricCoinvariants

/-! # Geometric sections of a Weil complex over a finite field -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

-- Use the identity structure morphism of the base, as in WeilComplex.cohomology.
attribute [local instance 1100] CategoryTheory.instOverClass

/-- On the geometric point, maps from the constant sheaf in degree `i` compute
cohomology in degree `i`. A map in the derived Weil category gives a fixed section,
computed by applying its cohomology sheaf map to the constant unit section. -/
def WeilPointSectionsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : WeilComplex k ℓ (Spec (.of k))) (i : ℤ),
    let U := WeilComplex.forget (k₀ := k) (l := ℓ) (X := Spec (.of k))
    let A := WeilSheaf.adicConstant k ℓ (Spec (.of k))
    let S := WeilComplex.singleComplex i A
    let H : FrobeniusModule.{u + 1, 0} (PadicAlgCl ℓ) :=
      WeilComplex.cohomologyFrobeniusModule (k₀ := k) (l := ℓ) K i
    ∃ e : (U.obj S ⟶ U.obj K) ≃ H.carrier,
      e 0 = 0 ∧ ∀ f : S ⟶ K,
        e (U.map f) = WeilSheaf.globalSectionsLinearMap
          ((WeilComplex.homologySheafSingleComplexIso i A).inv ≫
            (WeilComplex.homologySheaf i).map f)
          (ProEtale.oneGlobalSection (l := ℓ) (Spec (.of k) ↘ Spec (.of k)).geometricFiber) ∧
        H.frobenius (e (U.map f)) = e (U.map f)

end Langlands.Geometry.Perverse
