import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.CondensedRegularModuleIntegralPushforward
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceLocallyFinitelyPresentedOfRegular
import Langlands.Correspondence.Laumon.GeometricFiberFrobeniusRegularDifference

/-! # The regular-module and locally finitely presented Frobenius sequences -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The regular condensed coefficient module has the geometric-fibre Frobenius sequence. -/
theorem condensedFrobeniusSequenceRegular : CondensedFrobeniusSequenceRegularStatement.{u} := by
  intro k _ _ ℓ _ _ U t
  exact (frobeniusSequence_geometricFiberProj_iff (Profinite.padicAlgClRingObj ℓ) t
    (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U))).mpr
    ⟨unitIsoLocus_geometricFiber_regular t ℓ,
      transportAutSubIdEpi_geometricFiber_regular t ℓ,
      Langlands.ProEtale.rightAcyclic_geometricFiber_regular t ℓ⟩

/-- Over a separated finite-type scheme, every locally finitely presented condensed
coefficient module has the geometric-fibre Frobenius sequence. -/
theorem condensedFrobeniusSequenceLocallyFinitelyPresented :
    CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement.{u} :=
  condensedFrobeniusSequenceLocallyFinitelyPresented_of_regular condensedFrobeniusSequenceRegular

end Langlands.Henniart.Laumon
