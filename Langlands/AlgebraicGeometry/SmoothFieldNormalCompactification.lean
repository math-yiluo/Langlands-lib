import WeilConjectures.Compactification.Dense
import WeilConjectures.AlgebraicGeometry.Regular

/-! # Normal compactification of smooth connected schemes over a field -/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Langlands.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [Smooth p] [IsSeparated p] [QuasiCompact p]

private instance : IsOpenImmersion (denseCompactification p).i :=
  (denseCompactification p).isOpenImmersion

private instance : IsProper (denseCompactification p).g := (denseCompactification p).isProper

private instance : QuasiCompact (denseCompactification p).i := by
  let c := denseCompactification p
  have : QuasiCompact (c.i ≫ c.g) := c.comm ▸ (inferInstance : QuasiCompact p)
  exact QuasiCompact.of_comp c.i c.g

variable [ConnectedSpace X]

private theorem integralSource (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] : IsIntegral X := by
  have : IsRegular X := IsRegular.of_smooth f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact IsRegular.isIntegral X

/-- The relative normalization of the dense compactification in the open source. -/
def smoothFieldNormalCompactification : Compactification p :=
  let c := denseCompactification p
  have : IsIntegral X := integralSource p
  have : IsFinite c.i.fromNormalization := c.i.isFinite_fromNormalization c.g
  { Z := c.i.normalization
    g := c.i.fromNormalization ≫ c.g
    i := c.i.toNormalization
    comm := by rw [Scheme.Hom.toNormalization_fromNormalization_assoc, ← c.comm]
    isProper := inferInstance
    isOpenImmersion := inferInstance }

/-- The ambient scheme is integral and normal, and the open immersion has dense image. -/
theorem smoothFieldNormalCompactification_geometry :
    let c := smoothFieldNormalCompactification p
    IsIntegral c.Z ∧ IsDominant c.i ∧ ∀ z : c.Z, IsIntegrallyClosed (c.Z.presheaf.stalk z) := by
  let c := denseCompactification p
  have : IsRegular X := IsRegular.of_smooth p
  have : IsIntegral X := integralSource p
  exact ⟨inferInstanceAs (IsIntegral c.i.normalization),
    inferInstanceAs (IsDominant c.i.toNormalization),
    c.i.isIntegrallyClosed_stalk_normalization (IsRegular.isIntegrallyClosed_stalk (X := X))⟩

end Langlands.AlgebraicGeometry
