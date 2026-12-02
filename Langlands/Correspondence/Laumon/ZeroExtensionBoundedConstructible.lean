/-
The proof of `boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace` is adapted from
the proof of `ProEtale.CondensedRing.boundedConstructible_openImmersionLowerShriek_obj` in
weil-conjectures,
`WeilConjectures/SixFunctors/ProEtale/ModuleObject/Derived/BoundedConstructible.lean` at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, Copyright (c) 2026 Nailin Guan, released under the
Apache 2.0 license. Modified in Langlands-lib, 1 December 2026: the separated scheme of finite
type over a field is replaced by an arbitrary scheme whose underlying space is noetherian, taken
as a hypothesis instead of being derived from finite type.
-/
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible

/-!
# Bounded constructibility of the extension by zero

For an open immersion `j : U ⟶ X` into a scheme `X` whose underlying space is noetherian, the
extension by zero `j_! = D((j)_!open⟦Λ⟧)` maps bounded constructible complexes of module objects
over `Λ` on `U_proét` to bounded constructible complexes on `X_proét`
(`boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace`). weil-conjectures proves
this for separated schemes of finite type over a field
(`ProEtale.CondensedRing.boundedConstructible_openImmersionLowerShriek_obj`); the proof uses only
that the target is a noetherian topological space, and is repeated here for arbitrary schemes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- **Extension by zero preserves bounded constructibility.** For an open immersion `j : U ⟶ X`
with `X` a noetherian topological space, `j_! K` is bounded constructible whenever `K` is: `j_!` is
exact, so it commutes with the cohomology sheaves, and it preserves zero objects and constructible
module objects. -/
theorem boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [TopologicalSpace.NoetherianSpace X]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U)))
    (hK : boundedConstructible (condensedRingObj Λ U) K) :
    boundedConstructible (condensedRingObj Λ X) ((D((j)_!open⟦Λ⟧)).obj K) := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := (mem_boundedConstructible_iff _ K).1 hK
  refine (mem_boundedConstructible_iff _ _).2 ⟨⟨a, b, fun i hi ↦ ?_⟩, fun n ↦ ?_⟩
  · exact ((j)_!open⟦Λ⟧.map_isZero (hab i hi)).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso _ i).app K).symm
  · exact (isConstructibleModuleObject_openImmersionLowerShriek_obj Λ j _ (hc n)).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso _ n).app K)

end Langlands.Henniart.Laumon
