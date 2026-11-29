import Langlands.AbelianScheme.IsogenyInverse
import Langlands.AbelianScheme.IsogenyInverseSpecialization
import Langlands.GroupScheme.FiniteFlatKernelTorsion

/-! # Rational invertibility of an isogeny over a local affine base -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {A B : AbelianScheme (Spec (CommRingCat.of R))} {f : A ⟶ B}

/-- The rationalization of an isogeny over a local ring is invertible. -/
theorem IsIsogeny.isIso_rationalization_of_localRing (hf : IsIsogeny f) :
    IsIso ((rationalization (Spec (CommRingCat.of R))).map f) := by
  apply isogenyInverseStatement_of_commGroupScheme Langlands.CommGroupScheme.isogenyInverse
    _ A B f hf
  let K := Langlands.GroupScheme.kernel (groupHom f)
  let h := Langlands.GroupScheme.kernel_isPullback_scheme (groupHom f)
  let : IsFinite K.X.hom := MorphismProperty.of_isPullback h hf.1
  let : Flat K.X.hom := MorphismProperty.of_isPullback h hf.2.1
  obtain ⟨n, hn, hpt⟩ := Langlands.GroupScheme.exists_pow_eq_one_of_isFinite_of_flat K
  refine ⟨(n : ℤ), by exact_mod_cast hn.ne', ?_⟩
  apply Grp.hom_ext
  simpa only [Langlands.GroupScheme.multiplication_hom, Grp.Hom.hom_one,
    Mon.Hom.hom_one, zpow_natCast] using hpt K.X (𝟙 K.X)

/-- The inverse in the existing rational category, with the original abelian
schemes as its endpoints. -/
def localIsogenyInverse (hf : IsIsogeny f) : Hom0 B A := by
  let := hf.isIso_rationalization_of_localRing
  exact inv ((rationalization (Spec (CommRingCat.of R))).map f)

@[simp]
theorem comp0_localIsogenyInverse (hf : IsIsogeny f) :
    comp0 A B A (homToHom0 f) (localIsogenyInverse hf) = id0 A := by
  let := hf.isIso_rationalization_of_localRing
  exact IsIso.hom_inv_id ((rationalization (Spec (CommRingCat.of R))).map f)

@[simp]
theorem localIsogenyInverse_comp0 (hf : IsIsogeny f) :
    comp0 B A B (localIsogenyInverse hf) (homToHom0 f) = id0 B := by
  let := hf.isIso_rationalization_of_localRing
  exact IsIso.inv_hom_id ((rationalization (Spec (CommRingCat.of R))).map f)

end Langlands.AbelianScheme
