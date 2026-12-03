import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection

/-!
# Base change of extension by zero on the derived categories

The base change of extension by zero along an open immersion is extension by zero
along the pulled-back open immersion. The proof uses the open–closed detection of
isomorphisms on the ambient derived categories.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

set_option maxHeartbeats 600000 in
/-- Pulling back an extension by zero in a Cartesian square identifies it with
extension by zero of the pulled-back complex. -/
def derivedOpenExtensionPullbackIso {U U' X X' : Scheme.{u}}
    {j : U ⟶ X} {j' : U' ⟶ X'} {g : X' ⟶ X} {g' : U' ⟶ U}
    [IsOpenImmersion j] [IsOpenImmersion j'] [QuasiCompact j']
    (sq : IsPullback g' j' j g) (K : DΛ[U]) :
    L((g)^*⟦Λ⟧).obj (D((j)_!open⟦Λ⟧).obj K) ≅
      D((j')_!open⟦Λ⟧).obj (L((g')^*⟦Λ⟧).obj K) := by
  let c := j'.closedComplement
  have hc : IsCompl (Set.range c.base) (Set.range j'.base) := by
    rw [show Set.range c.base = (Set.range j'.base)ᶜ from j'.range_closedComplement]
    exact isCompl_compl.symm
  have hd : Disjoint (Set.range j.base) (Set.range (c ≫ g).base) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx⟩ ⟨y, hy⟩
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at hy
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback sq x (c.base y) (hx.trans hy.symm)
    exact Set.disjoint_left.mp hc.disjoint (Set.mem_range_self y) ⟨z, hz⟩
  let M := L((g)^*⟦Λ⟧).obj (D((j)_!open⟦Λ⟧).obj K)
  let a := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j
  let a' := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j'
  haveI : IsIso (a.unit.app K) := by dsimp only [a]; infer_instance
  haveI : IsIso (a'.unit.app (L((j')^*⟦Λ⟧).obj M)) := by dsimp only [a']; infer_instance
  haveI : IsIso (a'.counit.app M) := by
    apply (jointlyReflectIsomorphisms_leftDerivedUpperStar_of_isCompl Λ c j' hc).isIso_of_pairFunctor
    · exact IsIso.of_isIso_fac_left (hh := IsIso.id _) (a'.right_triangle_components M)
    · have h₁ := isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ j' c
        hc.symm.disjoint (L((j')^*⟦Λ⟧).obj M)
      have h₂ : IsZero (L((c)^*⟦Λ⟧).obj M) :=
        (isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ j (c ≫ g) hd K).of_iso
          ((leftDerivedUpperStarComp Λ c g).app _).symm
      exact h₁.isIso h₂ _
  exact (asIso (a'.counit.app M)).symm ≪≫
    D((j')_!open⟦Λ⟧).mapIso ((pullbackSquareComparison Λ sq.toCommSq).app _ ≪≫
      L((g')^*⟦Λ⟧).mapIso (asIso (a.unit.app K)).symm)

end Langlands.Henniart.Laumon
