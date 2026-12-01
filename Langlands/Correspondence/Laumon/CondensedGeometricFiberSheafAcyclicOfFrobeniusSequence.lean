import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence
import Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclic

/-! # Frobenius invariants of constructible sheaves from the Frobenius sequence -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  (X : Over (Spec (.of k)))

/-- If `ψ - 𝟙` is an epimorphism on `p_* p^* M` and `p^* M` is `p_*`-acyclic, then
`J₀ M = geometricFiberWeilLowerStar Λ X.hom M` is acyclic for the right adjoint
`geometricFiberWeilLowerStarRightAdjoint Λ X.hom`, with `Λ = Profinite.padicAlgClRingObj ℓ`. -/
theorem geometricFiberWeilLowerStarRightAdjoint_rightAcyclic_obj
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left))
    (hψ : IsoAlgebra.TransportAutSubIdEpi
      (geometricFiberProjLowerStarFrobeniusIso (Profinite.padicAlgClRingObj ℓ) X.hom)
      (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) X.hom.geometricFiberProj)
      ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom).obj M))
    (hp : (lowerStar (Profinite.padicAlgClRingObj ℓ) X.hom.geometricFiberProj).rightAcyclic
      ((upperStar (Profinite.padicAlgClRingObj ℓ) X.hom.geometricFiberProj).obj M)) :
    (geometricFiberWeilLowerStarRightAdjoint (Profinite.padicAlgClRingObj ℓ) X.hom).rightAcyclic
      ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom).obj M) :=
  IsoAlgebra.ofCompIsoRightAdjoint_rightAcyclic
    (geometricFiberProjLowerStarFrobeniusIso (Profinite.padicAlgClRingObj ℓ) X.hom)
    (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) X.hom.geometricFiberProj)
    hp hψ

/-- `CondensedGeometricFiberFrobeniusSequenceStatement` implies
`CondensedGeometricFiberSheafAcyclicStatement`. -/
theorem condensedGeometricFiberSheafAcyclic_of_frobeniusSequence
    (h : CondensedGeometricFiberFrobeniusSequenceStatement.{u}) :
    CondensedGeometricFiberSheafAcyclicStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ M hM
  obtain ⟨hA, hψ, hp⟩ := h k ℓ X M hM
  exact ⟨hA, geometricFiberWeilLowerStarRightAdjoint_rightAcyclic_obj ℓ X M hψ hp⟩

end Langlands.Henniart.Laumon
