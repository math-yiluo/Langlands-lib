import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerStarFullyFaithful
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.WeaklyEtale
import WeilConjectures.TraceFormula.ShriekTraceFunctionInduction

/-!
# The canonical map from the zero extension to the direct image

For an open immersion `j : U ⟶ X` of schemes and a complex `K` of module objects over `Λ` on
`U_proét`, the canonical map `j_! K ⟶ Rj_* K` is the adjoint, under `Lj^* ⊣ Rj_*`, of the inverse
of the unit `K ⟶ Lj^* j_! K` of `j_! ⊣ Lj^*`, which is an isomorphism. This module proves that the
map becomes an isomorphism after `Lj^*`, and that `Lw^* Rj_* K = 0` for every weakly étale
`w : W ⟶ X` whose range misses that of `j` (for any morphism `j`). Together with the vanishing
`Lw^* j_! K = 0` of weil-conjectures, these show that the canonical map is an isomorphism after
restriction to a scheme over `X` covered by such `U` and `W`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- For an open immersion `j`, the derived pullback `Lj^*` inverts the canonical map
`j_! K ⟶ Rj_* K`, the adjoint of the inverse of the unit `K ⟶ Lj^* j_! K`. -/
theorem isIso_leftDerivedUpperStar_map_homEquiv_inv_unit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))) :
    IsIso (L((j)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ j).homEquiv _ _
      (inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j).unit.app
        K)))) := by
  let adj := derivedUpperStarLowerStarAdjunction Λ j
  let x := inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j).unit.app K)
  have e : L((j)^*⟦Λ⟧).map (adj.homEquiv _ _ x) ≫ adj.counit.app K = x := by
    exact (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply x)
  have : IsIso (L((j)^*⟦Λ⟧).map (adj.homEquiv _ _ x) ≫ adj.counit.app K) := by
    rw [e]
    infer_instance
  have : IsIso adj.counit := isIso_derivedUpperStarLowerStarAdjunction_counit_of_isOpenImmersion Λ j
  exact IsIso.of_isIso_comp_right _ (adj.counit.app K)

/-- If the range of a weakly étale `w : W ⟶ X` misses the range of `j : U ⟶ X`, then
`Lw^* Rj_* K = 0`: by weakly étale base change it is computed on the empty scheme
`U ×_X W`. -/
theorem isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_of_disjoint {U W X : Scheme.{u}}
    (j : U ⟶ X) (w : W ⟶ X) [WeaklyEtale w]
    (hjw : Disjoint (Set.range j.base) (Set.range w.base))
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))) :
    IsZero (L((w)^*⟦Λ⟧).obj (R((j)_*⟦Λ⟧).obj K)) := by
  have : IsEmpty (pullback j w : Scheme.{u}) := ⟨fun p => hjw.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩
    (congrArg (fun f : pullback j w ⟶ X => f.base p) pullback.condition)⟩
  have sq := IsPullback.of_hasPullback j w
  have := isIso_baseChangeMap_of_weaklyEtale Λ sq
  refine IsZero.of_iso ?_ (asIso ((baseChangeMap Λ sq.toCommSq).app K))
  exact Functor.map_isZero R((pullback.snd j w)_*⟦Λ⟧)
    (isZero_derivedCategory_proEt_of_isEmpty (X := pullback j w) _
      (L((pullback.fst j w)^*⟦Λ⟧).obj K))

end Langlands.Henniart.Laumon
