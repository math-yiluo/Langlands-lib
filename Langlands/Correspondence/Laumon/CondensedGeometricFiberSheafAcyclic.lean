import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint
import Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnit
import Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso
import WeilConjectures.CategoryTheory.Abelian.RightDerived.Acyclic

/-! # Frobenius invariants of constructible sheaves on the geometric fibre -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Frobenius invariants of constructible sheaves.** For every finite field `k`, prime
`ℓ ≠ char k` and separated `k`-scheme `X` of finite type, with
`Λ = Profinite.padicAlgClRingObj ℓ`, and every constructible sheaf `M` of `Λ`-modules on the
pro-étale site of `X`: the unit `M ⟶ G (J₀ M)` of `geometricFiberWeilLowerStarAdjunction` is an
isomorphism, and `J₀ M` is acyclic for the right adjoint `G`
(`geometricFiberWeilLowerStarRightAdjoint`), i.e. `R^q G (J₀ M) = 0` for `q > 0`. -/
def CondensedGeometricFiberSheafAcyclicStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left)),
    IsConstructibleModuleObject (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left) M →
      Langlands.Adjunction.unitIsoLocus
          (geometricFiberWeilLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) X.hom) M ∧
        (geometricFiberWeilLowerStarRightAdjoint (Profinite.padicAlgClRingObj ℓ)
          X.hom).rightAcyclic
          ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom).obj M)

end Langlands.Henniart.Laumon
