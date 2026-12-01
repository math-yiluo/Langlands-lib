import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint
import Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnit
import Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso
import Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic
import WeilConjectures.CategoryTheory.Abelian.RightDerived.Acyclic

/-! # The Frobenius sequence of geometric-fibre pushforward on constructible sheaves -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The Frobenius sequence of constructible sheaves.** For every finite field `k`, prime
`ℓ ≠ char k` and separated `k`-scheme `X` of finite type, with `Λ = Profinite.padicAlgClRingObj ℓ`
and `p : X̄ ⟶ X` the projection of the geometric fibre, and every constructible sheaf `M` of
`Λ`-modules on the pro-étale site of `X`:
1. the unit `M ⟶ G (J₀ M)` of `geometricFiberWeilLowerStarAdjunction` is an isomorphism;
2. `ψ - 𝟙` is an epimorphism, for the Frobenius automorphism
   `ψ = IsoAlgebra.transportAut e (upperStarLowerStarAdjunction Λ p) (J₀ M)` of `p_* p^* M`
   obtained from the structure `e_M : (Fr⁻¹)_* p^* M ≅ p^* M` of `J₀ M` by transport along
   `p_*`, where `e = geometricFiberProjLowerStarFrobeniusIso Λ X.hom`;
3. `p^* M` is acyclic for `p_*`, i.e. `R^q p_* (p^* M) = 0` for `q > 0`.
Items 1 and 2 together say that `0 ⟶ M ⟶ p_* p^* M ⟶ p_* p^* M ⟶ 0`, with second map
`ψ - 𝟙`, is exact. -/
def CondensedGeometricFiberFrobeniusSequenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left)),
    IsConstructibleModuleObject (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left) M →
      Langlands.Adjunction.unitIsoLocus
          (geometricFiberWeilLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) X.hom) M ∧
        IsoAlgebra.TransportAutSubIdEpi
          (geometricFiberProjLowerStarFrobeniusIso (Profinite.padicAlgClRingObj ℓ) X.hom)
          (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) X.hom.geometricFiberProj)
          ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom).obj M) ∧
        (lowerStar (Profinite.padicAlgClRingObj ℓ) X.hom.geometricFiberProj).rightAcyclic
          ((upperStar (Profinite.padicAlgClRingObj ℓ) X.hom.geometricFiberProj).obj M)

end Langlands.Henniart.Laumon
