import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequence
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence

/-! # The geometric-fibre Frobenius sequence for the regular module -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- For a scheme over a finite field, the regular module of `ℚ̄_ℓ` satisfies the
Frobenius sequence and its pullback to the geometric fibre is pushforward acyclic. -/
def CondensedFrobeniusSequenceRegularStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (U : Scheme.{u}) (t : U ⟶ Spec (.of k)),
    IsoAlgebra.frobeniusSequence
      (geometricFiberProjLowerStarFrobeniusIso (Profinite.padicAlgClRingObj ℓ) t)
      (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) t.geometricFiberProj)
      (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U))

end Langlands.Henniart.Laumon
