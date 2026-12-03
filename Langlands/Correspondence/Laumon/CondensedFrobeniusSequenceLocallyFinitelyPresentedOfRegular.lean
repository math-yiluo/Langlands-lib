import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceLocal
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceRegular
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfFinitelyPresentedField

/-! # The locally finitely presented Frobenius sequence from the regular case -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The Frobenius sequence for the regular module implies the locally finitely presented
input of the constructible Frobenius sequence. -/
theorem condensedFrobeniusSequenceLocallyFinitelyPresented_of_regular
    (hreg : CondensedFrobeniusSequenceRegularStatement.{u}) :
    CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ M hM
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  exact frobeniusSequence_of_isLocallyFree (Profinite.padicAlgClRingObj ℓ) X.hom
    (hreg k ℓ) M (isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ X.left hM)

end Langlands.Henniart.Laumon
