import Langlands.Cohomology.TopologicalCohomologyPullback
import Langlands.Cohomology.RightDerivedAdditive

/-! # Multiples of coefficient maps on ordinary cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.TopologicalDerivedSections

variable {X Y : TopCat.{u}} (R : Type u) [CommRing R] (f : X ⟶ Y)

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "dir" => TopCat.Sheaf.pushforward Mod f

/-- Scaling a direct-image coefficient morphism by a natural number scales its
map on ordinary cohomology by the same number. -/
theorem cohomologyPushforwardMap_nsmul (i k : ℕ) {A : ModuleSheaf Y R} {B : ModuleSheaf X R}
    (a : A ⟶ (dir).obj B) :
    cohomologyPushforwardMap R f i (k • a) = k • cohomologyPushforwardMap R f i a := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction Mod f
  let b := (adj.homEquiv _ _).symm a
  have : (dir).Additive := ⟨fun {_ _} _ _ => rfl⟩
  have h : (adj.homEquiv A B).symm (k • a) = k • b := by
    apply (adj.homEquiv A B).injective
    rw [Equiv.apply_symm_apply, adj.homEquiv_unit, Functor.map_nsmul, Preadditive.comp_nsmul]
    rw [← adj.homEquiv_unit]
    exact congrArg (k • ·) (Equiv.apply_symm_apply _ _).symm
  have : (ordinaryCohomology X R i).Additive := by
    unfold ordinaryCohomology
    infer_instance
  change cohomologyPullbackMap R f i ((adj.homEquiv A B).symm (k • a)) =
    k • cohomologyPullbackMap R f i b
  rw [h, cohomologyPullbackMap, cohomologyPullbackMap, Functor.map_nsmul, Preadditive.comp_nsmul]

end Langlands.Cohomology.TopologicalDerivedSections
