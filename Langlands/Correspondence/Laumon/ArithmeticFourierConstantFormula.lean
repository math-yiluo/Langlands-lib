import Langlands.Correspondence.Laumon.ArithmeticFourierConstantFibre
import Langlands.Correspondence.Laumon.ArithmeticFourierConstantPunctured
import WeilConjectures.AlgebraicGeometry.AffineSpace.ZeroLocus

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 600000 in
/-- The arithmetic Fourier transform of the constant unit is the origin skyscraper
with Tate twist `(-1)` and cohomological shift `[-1]`. -/
theorem arithmeticFourier_constant (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    Nonempty ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (𝟙_ _) ≅
      (boundedConstructibleLowerStarOfIsProper ℓ (fourierOrigin k)).obj
        (boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-1))) := by
  let K := (boundedConstructibleArithmeticFourier k ℓ ψ).obj (𝟙_ _)
  let i := fourierOrigin k
  let j := fourierPuncturedInclusion k
  let I := boundedConstructibleUpperStar 𝐐[ℓ] ℓ i
  let P := boundedConstructibleLowerStarOfIsProper ℓ i
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (affineLine.zero k))
  have : QuasiCompact j.left := inferInstanceAs (QuasiCompact (puncturedLineInclusion k))
  have hz := isZero_arithmeticFourier_constant_punctured k ℓ ψ hψ
  have hz' : IsZero ((CondensedRing.upperStar 𝐐[ℓ] j.left).leftDerivedFunctor.obj K.obj) :=
    ((boundedConstructible _).ι.map_isZero hz).of_iso
      ((boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ j).app K).symm
  let adj := derivedUpperStarLowerStarAdjunction 𝐐[ℓ] i.left
  have : IsIso (adj.unit.app K.obj) :=
    isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isZero 𝐐[ℓ]
      j.left i.left (isCompl_fourierOrigin_punctured k) hz'
  let e₁ := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ i).app K
  let e₂ := (boundedConstructibleLowerStarOfIsProperCompatibility ℓ i).app (I.obj K)
  let R := (CondensedRing.lowerStar 𝐐[ℓ] i.left).rightDerivedFunctor
  have e : K ≅ P.obj (I.obj K) :=
    (ObjectProperty.fullyFaithfulι _).preimageIso
      (asIso (adj.unit.app K.obj) ≪≫ R.mapIso e₁.symm ≪≫ e₂.symm)
  obtain ⟨e₀⟩ := arithmeticFourier_constant_originFibre k ℓ ψ
  exact ⟨e ≪≫ P.mapIso e₀⟩

end Langlands.Henniart.Laumon
