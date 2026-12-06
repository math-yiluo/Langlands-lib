import Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeInputs
import Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement

/-!
# Specialization at the origin from the vanishing-cycle degree

`CurvePerverseOriginSpecializationMonoStatement` (module `CurvePerverseOriginGenericConeInputs`)
asserts that the specialization map of a perverse complex at the origin of the affine line is
injective on `𝓗⁻¹` over the generic point of the henselian trait.
`PerverseFiniteTraitVanishingDegreeStatement` (module `FourierFiniteCyclesReductionStatement`)
asserts that the vanishing-cycle stalk of such a complex at a finite point is concentrated in
degree `−1`. This file states that the second implies the first: the triangle
`i^* K → RΨ K → RΦ K →` of Laumon 1987, (2.3.2), printed pp. 159–160, makes the specialization
injective on `𝓗⁻¹` once `𝓗⁻² RΦ K = 0`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Injectivity of specialization at the origin from the vanishing-cycle degree** (Laumon 1987,
(2.3.2), printed pp. 159–160): `PerverseFiniteTraitVanishingDegreeStatement` implies
`CurvePerverseOriginSpecializationMonoStatement`, in the same universe `u`. -/
def CurvePerverseOriginSpecializationMonoReductionStatement : Prop :=
  PerverseFiniteTraitVanishingDegreeStatement.{u} →
    CurvePerverseOriginSpecializationMonoStatement.{u}

end Langlands.Henniart.Laumon
