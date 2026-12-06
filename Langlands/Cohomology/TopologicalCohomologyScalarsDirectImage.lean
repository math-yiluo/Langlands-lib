import Langlands.Cohomology.TopologicalCohomologyScalars

/-! # Scalar extension for direct-image coefficient morphisms -/

noncomputable section

open CategoryTheory

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.TopologicalDerivedSections

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  {X Y : TopCat.{u}} (g : X ⟶ Y)

set_option hygiene false in
local notation "res(" Z ")" => Langlands.Sheaf.RestrictScalarsSheaf.functor (X := Z) φ
set_option hygiene false in
local notation "dir(" L ")" => TopCat.Sheaf.pushforward (ModuleCat.{u} L) g

/-- In the direct-image convention, scalar extension of cohomology commutes
with pullback under the coefficient square into the direct images. -/
theorem cohomologyScalarExtensionMap_pushforward (n : ℕ)
    {A : ModuleSheaf Y R} {A' : ModuleSheaf X R} {B : ModuleSheaf Y S} {B' : ModuleSheaf X S}
    (a : A ⟶ (dir(R)).obj A') (b : B ⟶ (dir(S)).obj B')
    (s : A ⟶ (res(Y)).obj B) (t : A' ⟶ (res(X)).obj B')
    (h : s ≫ (res(Y)).map b = a ≫ (dir(R)).map t) :
    (ModuleCat.extendScalars φ).map (cohomologyPushforwardMap R g n a) ≫
        cohomologyScalarExtensionMap φ X n t =
      cohomologyScalarExtensionMap φ Y n s ≫ cohomologyPushforwardMap S g n b := by
  let adjR := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) g
  let adjS := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} S) g
  let a' := (adjR.homEquiv _ _).symm a
  let b' := (adjS.homEquiv _ _).symm b
  apply cohomologyScalarExtensionMap_pullback φ g n a' b' s t
  apply (adjR.homEquiv _ _).injective
  rw [adjR.homEquiv_naturality_left, adjR.homEquiv_naturality_right]
  let e := adjR.homEquiv ((res(Y)).obj B) ((res(X)).obj B')
  change s ≫ e (e.symm ((res(Y)).map ((adjS.homEquiv B B') b'))) =
    (adjR.homEquiv A A') a' ≫ (dir(R)).map t
  simp only [a', b', Equiv.apply_symm_apply]
  exact h

end Langlands.Cohomology.TopologicalDerivedSections
