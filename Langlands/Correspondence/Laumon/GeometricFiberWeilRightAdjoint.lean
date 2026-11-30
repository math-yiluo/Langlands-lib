import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraInvariants
import WeilConjectures.WeilSheaf.CondensedModelWeilDerived

/-! # A right adjoint of condensed geometric-fibre descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (.of k))

/-- Condensed geometric-fibre descent `geometricFiberWeilLowerStar Λ f` is the functor
`Langlands.IsoAlgebra.ofCompIso` of the Frobenius invariance `p^* ⋙ (Fr⁻¹)_* ≅ p^*` of the
pullback along the projection `p` of the geometric fibre. -/
lemma geometricFiberWeilLowerStar_eq_ofCompIso :
    geometricFiberWeilLowerStar Λ f =
      IsoAlgebra.ofCompIso (geometricFiberProjLowerStarFrobeniusIso Λ f) :=
  rfl

/-- **A right adjoint of condensed geometric-fibre descent**: a pair `(M, φ : (Fr⁻¹)_* M ≅ M)` on
the geometric fibre is sent to the Frobenius invariants of `p_* M`, the equalizer of the
automorphism of `p_* M` obtained from `φ` and the identity
(`Langlands.IsoAlgebra.ofCompIsoRightAdjoint` for the adjunction `p^* ⊣ p_*`). -/
def geometricFiberWeilLowerStarRightAdjoint :
    Endofunctor.IsoAlgebra (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv) ⥤
      CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1}) (condensedRingObj Λ X₀) :=
  IsoAlgebra.ofCompIsoRightAdjoint (geometricFiberProjLowerStarFrobeniusIso Λ f)
    (upperStarLowerStarAdjunction Λ f.geometricFiberProj)

/-- The adjunction between condensed geometric-fibre descent and
`geometricFiberWeilLowerStarRightAdjoint`. -/
def geometricFiberWeilLowerStarAdjunction :
    geometricFiberWeilLowerStar Λ f ⊣ geometricFiberWeilLowerStarRightAdjoint Λ f :=
  IsoAlgebra.ofCompIsoAdjunction _ _

/-- The right adjoint of condensed geometric-fibre descent is additive. -/
instance : (geometricFiberWeilLowerStarRightAdjoint Λ f).Additive := by
  dsimp only [geometricFiberWeilLowerStarRightAdjoint]
  infer_instance

end Langlands.Henniart.Laumon
