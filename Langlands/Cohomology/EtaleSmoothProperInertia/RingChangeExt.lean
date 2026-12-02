import WeilConjectures.SixFunctors.Etale.ConstantCohomologyExt
import WeilConjectures.SixFunctors.BaseChange.DerivedForget
import WeilConjectures.ConstructibleSheaf.Defs
import WeilConjectures.Algebra.Homology.DerivedCategory.Ext.MapBijectiveAcyclic
import Langlands.CategoryTheory.ExtMapTransfer

/-!
# Inverse image on `Ext` groups of étale sheaves of modules and of abelian sheaves
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open scoped AlgebraicGeometry.Etale
open Langlands.CategoryTheory.ExtMapTransfer

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

variable (Λ : Type (u + 1)) [CommRing Λ] {X Xt : Scheme.{u}} (h : Xt ⟶ X)

/-- The class `u : ℤ_X ⟶ Λ_X` of `1`, pulled back along `h` and composed with the comparison of
the pullback with the underlying abelian sheaf, induces bijections
`Hom(h^* Λ_X, T) ≃ Hom(h^* ℤ_X, T)` for every sheaf `T` of `Λ`-modules on `X'`. -/
theorem bijective_comp_forget₂_map_upperStar (T : Sheaf Xt.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    Function.Bijective (fun f : (h)^*[ModuleCat.{u + 1} Λ].obj
        (Sheaf.constantRing X.smallEtaleTopology Λ) ⟶ T =>
      ((h)^*[AddCommGrpCat.{u + 1}].map
          (Sheaf.constantIntToRing X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ) ≫
        (Etale.upperStarForget₂ Λ h).app (Sheaf.constantRing X.smallEtaleTopology Λ)) ≫
        (Etale.sheafForget₂ Λ Xt).map f) := by
  let adjΛ := Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h
  let adjA := Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} h
  have hc : (adjA.homEquiv _ _) ∘
        (fun f : (h)^*[ModuleCat.{u + 1} Λ].obj
            (Sheaf.constantRing X.smallEtaleTopology Λ) ⟶ T =>
          ((h)^*[AddCommGrpCat.{u + 1}].map
              (Sheaf.constantIntToRing X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ) ≫
            (Etale.upperStarForget₂ Λ h).app (Sheaf.constantRing X.smallEtaleTopology Λ)) ≫
            (Etale.sheafForget₂ Λ Xt).map f) =
      (fun g : Sheaf.constantRing X.smallEtaleTopology Λ ⟶ (h)_*[ModuleCat.{u + 1} Λ].obj T =>
          Sheaf.constantIntToRing X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ ≫
            (Etale.sheafForget₂ Λ X).map g) ∘ (adjΛ.homEquiv _ _) := by
    funext f
    simp only [Function.comp_apply, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    rw [Etale.upperStarForget₂_natTrans_app]
    have h₁ := Etale.unit_comp_lowerStar_map_upperStarForget₂Comparison Λ h
      (Sheaf.constantRing X.smallEtaleTopology Λ)
    erw [adjA.unit_naturality_assoc, reassoc_of% h₁]
    rfl
  rw [← Function.Bijective.of_comp_iff' (adjA.homEquiv _ _).bijective, hc]
  exact (Sheaf.bijective_comp_forget₂_map X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ
    _).comp (adjΛ.homEquiv _ _).bijective

variable [CompactSpace Xt] [QuasiSeparatedSpace Xt]

/-- On `X'` quasi-compact and quasi-separated, the map `e ↦ c ≫ e` identifies
`Ext^n(h^* Λ_X, F)`, computed with sheaves of `Λ`-modules, with `Ext^n(h^* ℤ_X, F)` of the
underlying abelian sheaves. Here `e` is taken to the underlying abelian sheaves, `≫` is the
composition of `Ext` classes in diagram order, and `c` is the degree-zero class of `h^* u`
followed by the comparison of the pullback with the underlying abelian sheaf. -/
theorem bijective_mapExtComp_upperStar_constantIntToRing
    (F : Sheaf Xt.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :
    Function.Bijective (fun e : Ext ((h)^*[ModuleCat.{u + 1} Λ].obj
        (Sheaf.constantRing X.smallEtaleTopology Λ)) F n =>
      (Ext.mk₀ ((h)^*[AddCommGrpCat.{u + 1}].map
          (Sheaf.constantIntToRing X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ) ≫
        (Etale.upperStarForget₂ Λ h).app (Sheaf.constantRing X.smallEtaleTopology Λ))).comp
        (e.mapExactFunctor (Etale.sheafForget₂ Λ Xt)) (zero_add n)) := by
  refine (Etale.sheafForget₂ Λ Xt).bijective_mapExtComp _ (fun Y => ?_) (fun I _ q => ?_) F n
  · have hcomp : ((Etale.sheafForget₂ Λ Xt).mapExtComp
        ((h)^*[AddCommGrpCat.{u + 1}].map
          (Sheaf.constantIntToRing X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ) ≫
        (Etale.upperStarForget₂ Λ h).app (Sheaf.constantRing X.smallEtaleTopology Λ)) Y 0) ∘
          Ext.mk₀ = Ext.mk₀ ∘ fun f =>
            ((h)^*[AddCommGrpCat.{u + 1}].map
              (Sheaf.constantIntToRing X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ) ≫
            (Etale.upperStarForget₂ Λ h).app (Sheaf.constantRing X.smallEtaleTopology Λ)) ≫
              (Etale.sheafForget₂ Λ Xt).map f := by
      funext f
      rw [Function.comp_apply, Functor.mapExtComp_apply, Ext.mapExactFunctor_mk₀,
        Ext.mk₀_comp_mk₀]
      rfl
    have hb := (Ext.mk₀_bijective _ _).comp (bijective_comp_forget₂_map_upperStar Λ h Y)
    rw [← hcomp] at hb
    exact (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).1 hb
  · let c := (Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} h).app
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    have := Etale.subsingleton_H_succ_sheafForget₂_obj_of_injective Λ Xt I q
    exact (bijective_mk₀_comp c.inv _ _).injective.subsingleton

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- **Inverse image on `Ext` groups of sheaves of modules and of their underlying abelian sheaves.**
For `h : X' ⟶ X` between quasi-compact quasi-separated schemes and a sheaf `F` of `Λ`-modules on
`X_ét`, inverse image is bijective on `Ext^n(Λ_X, F)` exactly when it is bijective on
`Ext^n(ℤ_X, F)` for the underlying abelian sheaf of `F`. -/
theorem bijective_mapExactFunctor_upperStar_iff_forget₂
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :
    Function.Bijective (fun e : Ext (Sheaf.constantRing X.smallEtaleTopology Λ) F n =>
        e.mapExactFunctor ((h)^*[ModuleCat.{u + 1} Λ])) ↔
      Function.Bijective (fun e : Ext (Sheaf.constantInt X.smallEtaleTopology)
          ((Etale.sheafForget₂ Λ X).obj F) n => e.mapExactFunctor ((h)^*[AddCommGrpCat.{u + 1}])) :=
  bijective_mapExactFunctor_iff_of_comm (Etale.sheafForget₂ Λ X) (Etale.sheafForget₂ Λ Xt)
    ((h)^*[ModuleCat.{u + 1} Λ]) ((h)^*[AddCommGrpCat.{u + 1}]) (Etale.upperStarForget₂ Λ h)
    (Sheaf.constantIntToRing X.smallEtaleTopology (Etale.terminalEtaleIsTerminal X) Λ) n
    (Etale.bijective_mapExtComp_constantIntToRing Λ X F n)
    (bijective_mapExtComp_upperStar_constantIntToRing Λ h _ n)

end Langlands.Cohomology.EtaleSmoothProperInertia
