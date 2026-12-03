import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.CategoryTheory.RightDerivedCoyonedaLinear

/-!
# Stalk cohomology as morphisms on the point

Let `x : Spec F ⟶ S` be a point of the strict special fibre and `π : Spec F ⟶ Spec ℤ` its structure map. The
`n`-th cohomology of the stalk coefficient complex `RΓ(Spec ℤ, Rπ_* Lx^* C)` of a complex `C`
(`pointStalkCohomology`) is the group of morphisms `Lπ^*(Λ[-n]) ⟶ Lx^* C` in the derived category
of the point, where `Λ[-n]` is the regular module in degree `n` on `Spec ℤ`. Under this
identification the action `pointStalkAction` of a map `τ` of the point becomes
`v ↦ c ≫ Lτ^*(v) ≫ t`, with `c : Lπ^* ⟶ Lτ^* Lπ^*` the comparison of `τ ≫ π = π` and `t` the
transport of the action, and the scalars act by precomposition.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

section Hom

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The scalars `Γ Λ` acting on the regular module over `Spec ℤ`, through which the terminal
sections `condensedRingCoefficientSections Λ specZ` are `Γ Λ`-modules. -/
abbrev specZScalars : MonObj.Γ Λ →+* (End (Mod.regular (condensedRingObj Λ specZ)))ᵐᵒᵖ :=
  (Mod.regularEndRingHom.op).comp
    ((RingEquiv.toOpposite _).toRingHom.comp (condensedRingScalarSections Λ specZ))

/-- The regular module over `Spec ℤ`, placed in degree `n`. -/
abbrev specZUnitShift (n : ℤ) :
    DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1})
      (condensedRingObj Λ specZ)) :=
  (shiftFunctor _ (-n)).obj ((DerivedCategory.singleFunctor _ 0).obj
    (Mod.regular (condensedRingObj Λ specZ)))

/-- `Hom(Λ[0], V[n]) ≃+ Hⁿ(RΓ(Spec ℤ, V))` (`rightDerivedCoyonedaSectionsAddEquiv`). -/
def specZSectionsAddEquiv (n : ℤ)
    (V : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1})
      (condensedRingObj Λ specZ))) :
    ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ specZ)) ⟶
        (shiftFunctor _ n).obj V) ≃+
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj V) :=
  Langlands.CategoryTheory.rightDerivedCoyonedaSectionsAddEquiv (specZScalars Λ) n V

theorem specZSectionsAddEquiv_naturality (n : ℤ)
    {V V' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1})
      (condensedRingObj Λ specZ))} (g : V ⟶ V')
    (u : (DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ specZ)) ⟶
        (shiftFunctor _ n).obj V) :
    specZSectionsAddEquiv Λ n V' (u ≫ (shiftFunctor _ n).map g) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map g)).hom
        (specZSectionsAddEquiv Λ n V u) :=
  Langlands.CategoryTheory.rightDerivedCoyonedaSectionsAddEquiv_naturality (specZScalars Λ) n g u

variable {F : Type u} [CommRing F]

omit [IsCommMonObj Λ] in
/-- A formal identity for an adjunction `Fπ ⊣ G` and a natural transformation
`c : Fπ ⟶ Fπ ⋙ Fτ`: `Fπ(v♯) ≫ c ≫ Fτ(ε) ≫ t = c ≫ Fτ(v) ≫ t` for `v : Fπ W ⟶ Q` with adjoint
`v♯ : W ⟶ G Q`. -/
theorem map_homEquiv_comp_comp_counit_comp {C D : Type*} [Category C] [Category D]
    {Fπ : D ⥤ C} {G : C ⥤ D} (Fτ : C ⥤ C) (c : Fπ ⟶ Fπ ⋙ Fτ) (adj : Fπ ⊣ G) {W : D} {Q Q' : C}
    (v : Fπ.obj W ⟶ Q) (t : Fτ.obj Q ⟶ Q') :
    Fπ.map (adj.homEquiv _ _ v) ≫ c.app (G.obj Q) ≫ Fτ.map (adj.counit.app Q) ≫ t =
      c.app W ≫ Fτ.map v ≫ t := by
  have h : Fπ.map (adj.homEquiv W Q v) ≫ adj.counit.app Q = v := by
    simp [Adjunction.homEquiv_unit]
  rw [c.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc, h]

/-- `Hⁿ(RΓ(Spec ℤ, Rπ_* P)) ≃+ Hom(Lπ^*(Λ[-n]), P)` for a complex `P` on the point `Spec F`. -/
def pointSectionsHomEquiv (n : ℤ)
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P)) ≃+
      (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ P) :=
  letI : (shiftEquiv' (DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1}) (condensedRingObj Λ specZ))) (-n) n
        (neg_add_cancel n)).functor.Additive :=
    inferInstanceAs (shiftFunctor _ (-n)).Additive
  (specZSectionsAddEquiv Λ n (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P)).symm.trans
    (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homAddEquiv _ _).symm.trans
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homAddEquiv _ _).symm)

theorem pointSectionsHomEquiv_apply (n : ℤ)
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F)))))
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P))) :
    pointSectionsHomEquiv Λ n P y =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _).symm
        (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).symm
          ((specZSectionsAddEquiv Λ n (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P)).symm y)) :=
  rfl

theorem pointSectionsHomEquiv_specZSectionsAddEquiv (n : ℤ)
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F)))))
    (z : (DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ specZ)) ⟶
        (shiftFunctor _ n).obj (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P)) :
    pointSectionsHomEquiv Λ n P (specZSectionsAddEquiv Λ n _ z) =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _).symm
        (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).symm z) :=
  (pointSectionsHomEquiv_apply Λ n P _).trans (congrArg
    (fun z' ↦ ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _).symm
      (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).symm z'))
    ((specZSectionsAddEquiv Λ n _).symm_apply_apply z))

/-- Under `pointSectionsHomEquiv`, the map induced by `ψ : Rπ_* P ⟶ Rπ_* P'` is the composition
with `ψ` through the adjunction `Lπ^* ⊣ Rπ_*`. -/
theorem pointSectionsHomEquiv_map (n : ℤ)
    {P P' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}
    (ψ : R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P ⟶ R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P')
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P))) :
    pointSectionsHomEquiv Λ n P'
        (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map ψ)).hom y) =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _).symm
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
          (pointSectionsHomEquiv Λ n P y) ≫ ψ) := by
  have hy := (specZSectionsAddEquiv Λ n (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P)).surjective y
  obtain ⟨w, hw⟩ := hy
  subst hw
  refine (congrArg (pointSectionsHomEquiv Λ n P') (specZSectionsAddEquiv_naturality Λ n ψ w).symm).trans ?_
  refine (pointSectionsHomEquiv_specZSectionsAddEquiv Λ n P' _).trans ?_
  refine (congrArg ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _).symm
    ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv_naturality_right_symm w ψ)).trans ?_
  refine congrArg (fun z ↦ ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _).symm
    (z ≫ ψ)) ?_
  exact ((Equiv.apply_symm_apply _ _).symm).trans (congrArg _
    (pointSectionsHomEquiv_specZSectionsAddEquiv Λ n P w).symm)

/-- The scalars of `Γ Λ` act on the regular module over `Spec ℤ` by central endomorphisms. -/
theorem specZScalars_central (a : MonObj.Γ Λ)
    (t : Mod.regular (condensedRingObj Λ specZ) ⟶ Mod.regular (condensedRingObj Λ specZ)) :
    t ≫ (specZScalars Λ a).unop.asHom = (specZScalars Λ a).unop.asHom ≫ t := by
  obtain ⟨s', hs'⟩ := Mod.regularEndRingHom_surjective (End.of t)
  have ht : t = (Mod.regularEndRingHom s').asHom := by rw [hs']
  have ha : (specZScalars Λ a).unop =
      Mod.regularEndRingHom (condensedRingScalarSections Λ specZ a) := rfl
  rw [ha, ht, ← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm]

/-- Under `pointSectionsHomEquiv`, a scalar `a ∈ Γ Λ` acts by precomposition with `Lπ^*` of the
multiplication by `a` on `Λ[-n]`. -/
theorem pointSectionsHomEquiv_smul (n : ℤ)
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F)))))
    (a : MonObj.Γ Λ)
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P))) :
    pointSectionsHomEquiv Λ n P (a • y) =
      L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).map ((shiftFunctor _ (-n)).map
          ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ a).unop.asHom)) ≫
        pointSectionsHomEquiv Λ n P y := by
  have hy := (specZSectionsAddEquiv Λ n (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P)).surjective y
  obtain ⟨w, hw⟩ := hy
  subst hw
  have h := Langlands.CategoryTheory.rightDerivedCoyonedaSectionsAddEquiv_smul (specZScalars Λ) n a
    (fun t ↦ specZScalars_central Λ a t) w
  refine (congrArg (pointSectionsHomEquiv Λ n P) h.symm).trans ?_
  refine (pointSectionsHomEquiv_specZSectionsAddEquiv Λ n P _).trans ?_
  refine (congrArg ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _).symm
    ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv_naturality_left_symm _ w)).trans ?_
  refine ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv_naturality_left_symm
    _ _).trans ?_
  exact congrArg (_ ≫ ·) (pointSectionsHomEquiv_specZSectionsAddEquiv Λ n P w).symm

/-- **The stalk action on morphisms.** Under `pointSectionsHomEquiv`, the action
`pointStalkAction` is `v ↦ c ≫ Lτ^*(v) ≫ t` with `c : Lπ^* ⟶ Lτ^* Lπ^*` the comparison of
`Spec τ ≫ π = π` and `t` the transport `pointStalkSemilinearTransport`. -/
theorem pointSectionsHomEquiv_pointStalkAction {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (n : ℤ) (y : pointStalkCohomology Λ f C x n) :
    pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj C)
        (((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction Λ f C act x σ hσ τ hx)).hom y) =
      (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (specZUnitShift Λ n) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj C) y) ≫
        pointStalkSemilinearTransport Λ C act x σ hσ τ hx := by
  refine (congrArg (fun g ↦ pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj C)
    (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map g).hom y))
    (pointStalkAction_eq_transport Λ C act x σ hσ τ hx)).trans ?_
  refine (pointSectionsHomEquiv_map Λ n _ y).trans ?_
  refine ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv_naturality_left_symm
    _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans ?_
  exact map_homEquiv_comp_comp_counit_comp _ _ _ _ _

end Hom

end Langlands.Henniart.Laumon
