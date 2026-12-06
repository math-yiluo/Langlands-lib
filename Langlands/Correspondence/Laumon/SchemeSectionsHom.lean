import Langlands.Correspondence.Laumon.PointStalkHom

/-!
# Derived sections as morphisms, and their restriction along scheme morphisms

For a scheme `Y` with structure map `π : Y ⟶ Spec ℤ`, the `n`-th cohomology of the derived
coefficient sections `RΓ(Spec ℤ, Rπ_* P)` of a complex `P` is the group of morphisms
`Lπ^*(Λ[-n]) ⟶ P` (`schemeSectionsHomEquiv`). This generalizes `pointSectionsHomEquiv` from points
to arbitrary schemes.

For a morphism `f : Y' ⟶ Y`, the restriction `schemeSectionsRestrict f` sends `w : Lπ^*(Λ[-n]) ⟶ Q`
to `Lπ'^*(Λ[-n]) ≅ Lf^* Lπ^*(Λ[-n]) ⟶ Lf^* Q`. It is the map induced on cohomology by the restriction
`Rπ_* Q ⟶ Rπ'_* Lf^* Q` given by the unit of `Lf^* ⊣ Rf_*` (`schemeSectionsRestrict_eq_homEquiv`),
so it is bijective whenever derived coefficient sections invert that unit.

The module also records how restriction transports maps `e : Ls^* Q ⟶ Q` for an endomorphism `s`
(the shape of the arithmetic actions on stalks): restriction along `f` with `f ≫ s = s' ≫ f`
intertwines `w ↦ (restriction of w along s) ≫ e` with the same construction for `s'` and the
pulled back map (`schemeSectionsRestrict_action`), and similarly for the adjunction of `Lj^* ⊣ Rj_*`
(`schemeSectionsCounit_action`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

variable {A B C : Type*} [Category A] [Category B] [Category C]

/-- For adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂` and an isomorphism `α : L₂ ≅ L₁` with conjugate
`β : R₁ ≅ R₂`, the adjoint over `L₂` of `h♯ ≫ β` is `α ≫ h` for every `h : L₁ U ⟶ X`. -/
theorem homEquiv_symm_homEquiv_comp_conjugateIsoEquiv_hom_app {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ≅ L₁) {U : A} {X : B} (h : L₁.obj U ⟶ X) :
    (adj₂.homEquiv _ _).symm (adj₁.homEquiv _ _ h ≫ (conjugateIsoEquiv adj₁ adj₂ α).hom.app X) =
      α.hom.app U ≫ h := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  change L₂.map _ ≫ L₂.map ((conjugateEquiv adj₁ adj₂ α.hom).app X) ≫ adj₂.counit.app X = _
  rw [conjugateEquiv_counit, ← Category.assoc, α.hom.naturality, Category.assoc]
  congr 1
  exact (adj₁.homEquiv_counit _ _ _).symm.trans ((adj₁.homEquiv _ _).symm_apply_apply h)

/-- For `h : L₁ U ⟶ X`, the adjoint of `L₂.map h : L₂ (L₁ U) ⟶ L₂ X` under the composite
adjunction `L₁ ⋙ L₂ ⊣ R₂ ⋙ R₁` is the adjoint of `h` under `L₁ ⊣ R₁` followed by `R₁` of the
unit of `L₂ ⊣ R₂` at `X`. -/
theorem homEquiv_comp_unit {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ C} {R₂ : C ⥤ B}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {U : A} {X : B} (h : L₁.obj U ⟶ X) :
    adj₁.homEquiv _ _ h ≫ R₁.map (adj₂.unit.app X) =
      (adj₁.comp adj₂).homEquiv _ _ (L₂.map h) := by
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [Adjunction.homEquiv_unit]
  simp

/-- The diagram chase behind `schemeSectionsRestrict_restrict`. -/
theorem comp_comp_eq_of_comp_eq {E : Type*} [Category E] {X Y Z W Q R : E} {ca : X ⟶ Y}
    {mcb : Y ⟶ Z} {cab : X ⟶ W} {κ : W ⟶ Z} (h : cab ≫ κ = ca ≫ mcb) {mw : Z ⟶ R} {lw : W ⟶ Q}
    {κQ : Q ⟶ R} (nat : lw ≫ κQ = κ ≫ mw) : ca ≫ mcb ≫ mw = (cab ≫ lw) ≫ κQ := by
  rw [Category.assoc, nat, reassoc_of% h]

/-- The diagram chase behind `schemeSectionsRestrict_restrict_of_comm`. -/
theorem comp_eq_comp_inv_comp {E : Type*} [Category E] {X A B C D : E} {r₁ : X ⟶ A}
    {e : A ⟶ B} {r₂ : X ⟶ B} (h : r₁ ≫ e = r₂) (c : A ≅ C) (c' : B ⟶ D) :
    r₂ ≫ c' = (r₁ ≫ c.hom) ≫ c.inv ≫ e ≫ c' := by
  rw [← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The diagram chase behind `schemeSectionsCounit_action`, for an adjunction `Lj ⊣ Rj`, an
isomorphism `θ : Lt ⋙ Lj ≅ Lj ⋙ Lg` with inverse `θ'`, and "restriction" maps `rj`, `rt`, `rg`
compatible with composition. The compatibility `h₁` of `rj ∘ rt` with `rg ∘ rj` is assumed for all
targets `Q`, not only for the target `Rj P` at which it is used. -/
theorem comp_counit_eq_of_restrict {B C : Type*} [Category B] [Category C]
    {Lj : B ⥤ C} {Rj : C ⥤ B} {Lt : B ⥤ B} {Lg : C ⥤ C}
    (adj : Lj ⊣ Rj) (θ : Lt ⋙ Lj ≅ Lj ⋙ Lg) (θ' : Lj ⋙ Lg ≅ Lt ⋙ Lj) (hθ : θ' = θ.symm)
    {UB : B} {UC : C} (rj : ∀ {Q : B}, (UB ⟶ Q) → (UC ⟶ Lj.obj Q))
    (rt : ∀ {Q : B}, (UB ⟶ Q) → (UB ⟶ Lt.obj Q)) (rg : ∀ {Q : C}, (UC ⟶ Q) → (UC ⟶ Lg.obj Q))
    (hrj : ∀ {Q Q' : B} (a : UB ⟶ Q) (b : Q ⟶ Q'), rj (a ≫ b) = rj a ≫ Lj.map b)
    (hrg : ∀ {Q Q' : C} (a : UC ⟶ Q) (b : Q ⟶ Q'), rg (a ≫ b) = rg a ≫ Lg.map b)
    (h₁ : ∀ {Q : B} (w : UB ⟶ Q), rj (rt w) = rg (rj w) ≫ θ'.hom.app Q)
    {P P' : C} (e : Lg.obj P ⟶ P') (v : UB ⟶ Rj.obj P) :
    rj (rt v ≫ (mateEquiv adj adj θ.hom).app P ≫ Rj.map e) ≫ adj.counit.app P' =
      rg (rj v ≫ adj.counit.app P) ≫ e := by
  subst hθ
  have h₂ := mateEquiv_counit adj adj θ.hom P
  have h₃ := adj.counit_naturality e
  rw [hrj, h₁, hrg, Functor.map_comp]
  simp only [Category.assoc, Iso.symm_hom, Functor.comp_obj, Functor.id_obj] at h₂ h₃ ⊢
  rw [h₃, reassoc_of% h₂, Iso.inv_hom_id_app_assoc]

/-- For adjunctions `L ⊣ R`, `Lj ⊣ Rj`, `Lp ⊣ Rp` and `α : Lp ≅ L ⋙ Lj`, the adjoint over `Lp`
of `α ≫ Lj(v) ≫ ε` is the adjoint over `L` of `v` followed by the conjugate `Rj ⋙ R ≅ Rp`. -/
theorem homEquiv_comp_map_comp_counit {L : A ⥤ B} {R : B ⥤ A} {Lj : B ⥤ C} {Rj : C ⥤ B}
    {Lp : A ⥤ C} {Rp : C ⥤ A} (adj : L ⊣ R) (adjj : Lj ⊣ Rj) (adjp : Lp ⊣ Rp)
    (α : Lp ≅ L ⋙ Lj) {U : A} {P : C} (v : L.obj U ⟶ Rj.obj P) :
    adjp.homEquiv _ _ (α.hom.app U ≫ Lj.map v ≫ adjj.counit.app P) =
      adj.homEquiv _ _ v ≫ (conjugateIsoEquiv (adj.comp adjj) adjp α).hom.app P := by
  have h := homEquiv_symm_homEquiv_comp_conjugateIsoEquiv_hom_app (adj.comp adjj) adjp α
    (Lj.map v ≫ adjj.counit.app P)
  have hv : (adj.comp adjj).homEquiv _ _ (Lj.map v ≫ adjj.counit.app P) =
      adj.homEquiv _ _ v := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
    congr 1
    exact ((adjj.homEquiv _ _).eq_symm_apply).1 (adjj.homEquiv_counit _ _ _).symm
  rw [hv] at h
  rw [← h, Equiv.apply_symm_apply]
  rfl

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- The pullback `Lπ^*(Λ[-n])` of the regular module in degree `n` to a scheme. -/
abbrev schemeSectionsUnit (Y : Scheme.{u}) (n : ℤ) : DΛ[Λ, Y] :=
  L((toSpecZ Y)^*⟦Λ⟧).obj (specZUnitShift Λ n)

/-- The `n`-th cohomology of the derived coefficient sections of a complex on a scheme. -/
abbrev schemeSectionsCohomology {Y : Scheme.{u}} (n : ℤ) (P : DΛ[Λ, Y]) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
      (R((toSpecZ Y)_*⟦Λ⟧).obj P))

section HomEquiv

variable {Y Y' : Scheme.{u}}

/-- `Hⁿ(RΓ(Spec ℤ, Rπ_* P)) ≃+ Hom(Lπ^*(Λ[-n]), P)` for a complex `P` on a scheme `Y`. -/
def schemeSectionsHomEquiv (n : ℤ) (P : DΛ[Λ, Y]) :
    schemeSectionsCohomology Λ n P ≃+ (schemeSectionsUnit Λ Y n ⟶ P) :=
  letI : (shiftEquiv' (DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1}) (condensedRingObj Λ specZ))) (-n) n
        (neg_add_cancel n)).functor.Additive :=
    inferInstanceAs (shiftFunctor _ (-n)).Additive
  (specZSectionsAddEquiv Λ n (R((toSpecZ Y)_*⟦Λ⟧).obj P)).symm.trans
    (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homAddEquiv _ _).symm.trans
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homAddEquiv _ _).symm)

theorem schemeSectionsHomEquiv_apply (n : ℤ) (P : DΛ[Λ, Y]) (y : schemeSectionsCohomology Λ n P) :
    schemeSectionsHomEquiv Λ n P y =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _).symm
        (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).symm
          ((specZSectionsAddEquiv Λ n (R((toSpecZ Y)_*⟦Λ⟧).obj P)).symm y)) :=
  rfl

theorem schemeSectionsHomEquiv_specZSectionsAddEquiv (n : ℤ) (P : DΛ[Λ, Y])
    (z : (DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ specZ)) ⟶
        (shiftFunctor _ n).obj (R((toSpecZ Y)_*⟦Λ⟧).obj P)) :
    schemeSectionsHomEquiv Λ n P (specZSectionsAddEquiv Λ n _ z) =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _).symm
        (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).symm z) :=
  (schemeSectionsHomEquiv_apply Λ n P _).trans (congrArg
    (fun z' ↦ ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _).symm
      (((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).symm z'))
    ((specZSectionsAddEquiv Λ n _).symm_apply_apply z))

/-- Under `schemeSectionsHomEquiv`, the map induced by `ψ : Rπ_* P ⟶ Rπ'_* P'` (for complexes on
two schemes) is the composition with `ψ` through the adjunctions `Lπ^* ⊣ Rπ_*` and
`Lπ'^* ⊣ Rπ'_*`. -/
theorem schemeSectionsHomEquiv_map (n : ℤ) {P : DΛ[Λ, Y]} {P' : DΛ[Λ, Y']}
    (ψ : R((toSpecZ Y)_*⟦Λ⟧).obj P ⟶ R((toSpecZ Y')_*⟦Λ⟧).obj P')
    (y : schemeSectionsCohomology Λ n P) :
    schemeSectionsHomEquiv Λ n P'
        (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map ψ)).hom y) =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _).symm
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _
          (schemeSectionsHomEquiv Λ n P y) ≫ ψ) := by
  obtain ⟨w, rfl⟩ := (specZSectionsAddEquiv Λ n (R((toSpecZ Y)_*⟦Λ⟧).obj P)).surjective y
  refine (congrArg (schemeSectionsHomEquiv Λ n P')
    (specZSectionsAddEquiv_naturality Λ n ψ w).symm).trans ?_
  refine (schemeSectionsHomEquiv_specZSectionsAddEquiv Λ n P' _).trans ?_
  refine (congrArg ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _).symm
    ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv_naturality_right_symm
      w ψ)).trans ?_
  refine congrArg (fun z ↦ ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _).symm
    (z ≫ ψ)) ?_
  exact ((Equiv.apply_symm_apply _ _).symm).trans (congrArg _
    (schemeSectionsHomEquiv_specZSectionsAddEquiv Λ n P w).symm)

/-- If derived coefficient sections invert `ψ : Rπ_* P ⟶ Rπ'_* P'`, the composition with `ψ`
through the adjunctions is bijective on morphisms out of `Lπ^*(Λ[-n])`. -/
theorem bijective_schemeSectionsHom_comp (n : ℤ) {P : DΛ[Λ, Y]} {P' : DΛ[Λ, Y']}
    (ψ : R((toSpecZ Y)_*⟦Λ⟧).obj P ⟶ R((toSpecZ Y')_*⟦Λ⟧).obj P')
    (hψ : IsIso ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map ψ)) :
    Function.Bijective (fun w : schemeSectionsUnit Λ Y n ⟶ P ↦
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _).symm
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _ w ≫ ψ)) := by
  have hH : Function.Bijective (fun y ↦ ((DerivedCategory.homologyFunctor
      (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map ψ)).hom y) :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).mapIso
      (asIso ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        ψ))).toLinearEquiv.bijective
  have key : (fun w : schemeSectionsUnit Λ Y n ⟶ P ↦
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _).symm
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _ w ≫ ψ)) =
      (schemeSectionsHomEquiv Λ n P') ∘ (fun y ↦ ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map ψ)).hom y) ∘
        (schemeSectionsHomEquiv Λ n P).symm := by
    funext w
    simp only [Function.comp_apply]
    refine Eq.trans ?_ (schemeSectionsHomEquiv_map Λ n ψ _).symm
    rw [AddEquiv.apply_symm_apply]
  rw [key]
  exact (schemeSectionsHomEquiv Λ n P').bijective.comp
    (hH.comp (schemeSectionsHomEquiv Λ n P).symm.bijective)

end HomEquiv

section Restrict

variable {Y Y' Y'' : Scheme.{u}}

/-- The restriction of `w : Lπ^*(Λ[-n]) ⟶ Q` along `f : Y' ⟶ Y`: the comparison
`Lπ'^*(Λ[-n]) ≅ Lf^* Lπ^*(Λ[-n])` followed by `Lf^* w`. -/
def schemeSectionsRestrict (f : Y' ⟶ Y) (n : ℤ) {Q : DΛ[Λ, Y]}
    (w : schemeSectionsUnit Λ Y n ⟶ Q) : schemeSectionsUnit Λ Y' n ⟶ L((f)^*⟦Λ⟧).obj Q :=
  (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ f)).hom.app (specZUnitShift Λ n) ≫
    L((f)^*⟦Λ⟧).map w

theorem schemeSectionsRestrict_comp (f : Y' ⟶ Y) (n : ℤ) {Q Q' : DΛ[Λ, Y]}
    (w : schemeSectionsUnit Λ Y n ⟶ Q) (g : Q ⟶ Q') :
    schemeSectionsRestrict Λ f n (w ≫ g) =
      schemeSectionsRestrict Λ f n w ≫ L((f)^*⟦Λ⟧).map g := by
  rw [schemeSectionsRestrict, schemeSectionsRestrict, Functor.map_comp, Category.assoc]

theorem schemeSectionsRestrict_add (f : Y' ⟶ Y) (n : ℤ) {Q : DΛ[Λ, Y]}
    (w w' : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ f n (w + w') =
      schemeSectionsRestrict Λ f n w + schemeSectionsRestrict Λ f n w' := by
  rw [schemeSectionsRestrict, schemeSectionsRestrict, schemeSectionsRestrict, Functor.map_add,
    Preadditive.comp_add]

/-- Restriction along `f` as an additive map. -/
def schemeSectionsRestrictHom (f : Y' ⟶ Y) (n : ℤ) (Q : DΛ[Λ, Y]) :
    (schemeSectionsUnit Λ Y n ⟶ Q) →+ (schemeSectionsUnit Λ Y' n ⟶ L((f)^*⟦Λ⟧).obj Q) :=
  AddMonoidHom.mk' (schemeSectionsRestrict Λ f n) (schemeSectionsRestrict_add Λ f n)

/-- Restriction in two steps is restriction along the composite, followed by the composition
isomorphism `L(a ≫ b)^* ≅ Lb^* ⋙ La^*`. -/
theorem schemeSectionsRestrict_restrict (a : Y'' ⟶ Y') (b : Y' ⟶ Y) (n : ℤ) {Q : DΛ[Λ, Y]}
    (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ a n (schemeSectionsRestrict Λ b n w) =
      schemeSectionsRestrict Λ (a ≫ b) n w ≫ (leftDerivedUpperStarComp Λ a b).hom.app Q := by
  have h := leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : a ≫ b = a ≫ b) (comp_toSpecZ b)
    (comp_toSpecZ (a ≫ b)) (comp_toSpecZ a) (specZUnitShift Λ n)
  have nat : L((a ≫ b)^*⟦Λ⟧).map w ≫ (leftDerivedUpperStarComp Λ a b).hom.app Q =
      (leftDerivedUpperStarComp Λ a b).hom.app (schemeSectionsUnit Λ Y n) ≫
        L((a)^*⟦Λ⟧).map (L((b)^*⟦Λ⟧).map w) :=
    (leftDerivedUpperStarComp Λ a b).hom.naturality w
  simp only [schemeSectionsRestrict, Functor.map_comp]
  exact comp_comp_eq_of_comp_eq h nat

/-- Restriction along equal morphisms agrees up to the induced `eqToHom`. -/
theorem schemeSectionsRestrict_eqToHom {f g : Y' ⟶ Y} (h : f = g) (n : ℤ) {Q : DΛ[Λ, Y]}
    (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ f n w ≫
        eqToHom (by rw [h] : L((f)^*⟦Λ⟧).obj Q = L((g)^*⟦Λ⟧).obj Q) =
      schemeSectionsRestrict Λ g n w := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- **Restriction along commuting squares.** For `f : Y' ⟶ Y` and `s : Y ⟶ Y`, `s' : Y' ⟶ Y'`
with `f ≫ s = s' ≫ f`, restricting along `s` and then along `f` is restricting along `f` and then
along `s'`, followed by the pullback comparison `Ls'^* Lf^* ≅ Lf^* Ls^*` of the square. -/
theorem schemeSectionsRestrict_restrict_of_comm (f : Y' ⟶ Y) {s : Y ⟶ Y} {s' : Y' ⟶ Y'}
    (sq : CommSq f s' s f) (n : ℤ) {Q : DΛ[Λ, Y]} (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ f n (schemeSectionsRestrict Λ s n w) =
      schemeSectionsRestrict Λ s' n (schemeSectionsRestrict Λ f n w) ≫
        (pullbackSquareComparison Λ sq).hom.app Q := by
  rw [schemeSectionsRestrict_restrict, schemeSectionsRestrict_restrict,
    pullbackSquareComparison_hom_app]
  exact comp_eq_comp_inv_comp (schemeSectionsRestrict_eqToHom Λ sq.w.symm n w)
    ((leftDerivedUpperStarComp Λ s' f).app Q) _

/-- **Restriction intertwines the actions.** For `f : Y' ⟶ Y` and endomorphisms `s` of `Y` and
`s'` of `Y'` with `f ≫ s = s' ≫ f`, restriction along `f` carries `w ↦ (w restricted along s) ≫ e`
to `v ↦ (v restricted along s') ≫ θ ≫ Lf^* e`, with `θ : Ls'^* Lf^* ⟶ Lf^* Ls^*` the pullback
comparison of the square. -/
theorem schemeSectionsRestrict_action (f : Y' ⟶ Y) {s : Y ⟶ Y} {s' : Y' ⟶ Y'}
    (sq : CommSq f s' s f) (n : ℤ) {Q : DΛ[Λ, Y]} (e : L((s)^*⟦Λ⟧).obj Q ⟶ Q)
    (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ f n (schemeSectionsRestrict Λ s n w ≫ e) =
      schemeSectionsRestrict Λ s' n (schemeSectionsRestrict Λ f n w) ≫
        (pullbackSquareComparison Λ sq).hom.app Q ≫ L((f)^*⟦Λ⟧).map e := by
  rw [schemeSectionsRestrict_comp, schemeSectionsRestrict_restrict_of_comm Λ f sq,
    Category.assoc]

/-- Restriction commutes with precomposition by the pullback of an endomorphism of `Λ[-n]`. -/
theorem schemeSectionsRestrict_precomp (r : Y' ⟶ Y) (n : ℤ)
    (m : specZUnitShift Λ n ⟶ specZUnitShift Λ n) {Q : DΛ[Λ, Y]}
    (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ r n (L((toSpecZ Y)^*⟦Λ⟧).map m ≫ w) =
      L((toSpecZ Y')^*⟦Λ⟧).map m ≫ schemeSectionsRestrict Λ r n w := by
  have nat := (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ r)).hom.naturality m
  rw [schemeSectionsRestrict, schemeSectionsRestrict, Functor.map_comp, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ L((r)^*⟦Λ⟧).map w) nat.symm

/-- Restriction as composition through the adjunctions, for an arbitrary structure map `p` with
`r ≫ π_Y = p`: the comparison `Lp^* ≅ Lr^* Lπ_Y^*` followed by `Lr^* w` is adjoint to the
adjoint of `w`, followed by `Rπ_Y*` of the unit of `Lr^* ⊣ Rr_*` and the composition
isomorphism `Rπ_Y* Rr_* ≅ R(r ≫ π_Y)_* = Rp_*`. -/
theorem compOfEq_hom_app_comp_map_eq_homEquiv_symm (r : Y' ⟶ Y) {p : Y' ⟶ specZ}
    (h : r ≫ toSpecZ Y = p) (n : ℤ) {Q : DΛ[Λ, Y]} (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    (leftDerivedUpperStarCompOfEq Λ h).hom.app (specZUnitShift Λ n) ≫ L((r)^*⟦Λ⟧).map w =
      ((derivedUpperStarLowerStarAdjunction Λ p).homEquiv _ _).symm
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _ w ≫
          R((toSpecZ Y)_*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ r).unit.app Q) ≫
          (rightDerivedLowerStarComp Λ r (toSpecZ Y)).hom.app (L((r)^*⟦Λ⟧).obj Q) ≫
          eqToHom (congrArg (fun q ↦ (R((q)_*⟦Λ⟧)).obj (L((r)^*⟦Λ⟧).obj Q)) h)) := by
  subst h
  rw [eqToHom_refl, Category.comp_id, ← Category.assoc, homEquiv_comp_unit]
  exact (homEquiv_symm_homEquiv_comp_conjugateIsoEquiv_hom_app _ _ _ _).symm

/-- **Restriction is induced by the unit.** Restriction along `r` is the composition, through
the adjunctions, with `Rπ_Y*` of the unit of `Lr^* ⊣ Rr_*` and the composition isomorphism
`Rπ_Y* Rr_* ≅ Rπ_{Y'}*`. -/
theorem schemeSectionsRestrict_eq_homEquiv (r : Y' ⟶ Y) (n : ℤ) {Q : DΛ[Λ, Y]}
    (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ r n w =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _).symm
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _ w ≫
          R((toSpecZ Y)_*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ r).unit.app Q) ≫
          (rightDerivedLowerStarComp Λ r (toSpecZ Y)).hom.app (L((r)^*⟦Λ⟧).obj Q) ≫
          eqToHom (congrArg (fun q ↦ (R((q)_*⟦Λ⟧)).obj (L((r)^*⟦Λ⟧).obj Q))
            (comp_toSpecZ r))) :=
  compOfEq_hom_app_comp_map_eq_homEquiv_symm Λ r (comp_toSpecZ r) n w

/-- Restriction along `r` is bijective whenever derived coefficient sections invert `Rπ_Y*` of
the unit `Q ⟶ Rr_* Lr^* Q`. -/
theorem bijective_schemeSectionsRestrict (r : Y' ⟶ Y) (n : ℤ) (Q : DΛ[Λ, Y])
    (h : IsIso ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
      (R((toSpecZ Y)_*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ r).unit.app Q)))) :
    Function.Bijective (schemeSectionsRestrict Λ r n (Q := Q)) := by
  rw [funext (schemeSectionsRestrict_eq_homEquiv Λ r n (Q := Q))]
  refine bijective_schemeSectionsHom_comp Λ n _ ?_
  rw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' h (IsIso.comp_isIso' (Functor.map_isIso _ _)
    (Functor.map_isIso _ (eqToHom _)))

/-- Restricting along `b` and then along `a` is bijective whenever restricting along `a ≫ b` is:
the two differ by the composition isomorphism `L(a ≫ b)^* ≅ Lb^* ⋙ La^*`. -/
theorem bijective_schemeSectionsRestrict_restrict (a : Y'' ⟶ Y') (b : Y' ⟶ Y) (n : ℤ)
    (Q : DΛ[Λ, Y]) (h : Function.Bijective (schemeSectionsRestrict Λ (a ≫ b) n (Q := Q))) :
    Function.Bijective (fun w : schemeSectionsUnit Λ Y n ⟶ Q ↦
      schemeSectionsRestrict Λ a n (schemeSectionsRestrict Λ b n w)) := by
  have e : (fun w : schemeSectionsUnit Λ Y n ⟶ Q ↦
      schemeSectionsRestrict Λ a n (schemeSectionsRestrict Λ b n w)) =
      (fun v ↦ v ≫ (leftDerivedUpperStarComp Λ a b).hom.app Q) ∘
        schemeSectionsRestrict Λ (a ≫ b) n :=
    funext fun w ↦ schemeSectionsRestrict_restrict Λ a b n w
  rw [e]
  exact (Function.bijective_iff_has_inverse.2
    ⟨fun v ↦ v ≫ (leftDerivedUpperStarComp Λ a b).inv.app Q,
      fun v ↦ by simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id],
      fun v ↦ by simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]⟩).comp h

end Restrict

section Adjoint

variable {Y Y' : Scheme.{u}}

/-- The adjoint step along `j : Y' ⟶ Y`: a morphism `v : Lπ_Y^*(Λ[-n]) ⟶ Rj_* P` is sent to its
restriction along `j` followed by the counit `Lj^* Rj_* P ⟶ P`. -/
def schemeSectionsCounit (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']}
    (v : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) : schemeSectionsUnit Λ Y' n ⟶ P :=
  schemeSectionsRestrict Λ j n v ≫ (derivedUpperStarLowerStarAdjunction Λ j).counit.app P

theorem homEquiv_compOfEq_hom_app_comp_map_comp_counit (j : Y' ⟶ Y) {p : Y' ⟶ specZ}
    (h : j ≫ toSpecZ Y = p) (n : ℤ) {P : DΛ[Λ, Y']}
    (v : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) :
    (derivedUpperStarLowerStarAdjunction Λ p).homEquiv _ _
        ((leftDerivedUpperStarCompOfEq Λ h).hom.app (specZUnitShift Λ n) ≫
          L((j)^*⟦Λ⟧).map v ≫ (derivedUpperStarLowerStarAdjunction Λ j).counit.app P) =
      (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _ v ≫
        (rightDerivedLowerStarComp Λ j (toSpecZ Y)).hom.app P ≫
        eqToHom (congrArg (fun q ↦ (R((q)_*⟦Λ⟧)).obj P) h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact homEquiv_comp_map_comp_counit _ _ _ _ v

/-- The adjoint of `schemeSectionsCounit j v` is the adjoint of `v` followed by the composition
isomorphism `Rπ_Y* Rj_* ≅ Rπ_{Y'}*`. -/
theorem homEquiv_schemeSectionsCounit (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']}
    (v : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) :
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _
        (schemeSectionsCounit Λ j n v) =
      (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _ v ≫
        (rightDerivedLowerStarComp Λ j (toSpecZ Y)).hom.app P ≫
        eqToHom (congrArg (fun q ↦ (R((q)_*⟦Λ⟧)).obj P) (comp_toSpecZ j)) := by
  rw [schemeSectionsCounit, schemeSectionsRestrict, Category.assoc]
  exact homEquiv_compOfEq_hom_app_comp_map_comp_counit Λ j (comp_toSpecZ j) n v

/-- The inverse of the adjoint step: `w : Lπ_{Y'}^*(Λ[-n]) ⟶ P` is sent to the morphism
`Lπ_Y^*(Λ[-n]) ⟶ Rj_* P` adjoint to the adjoint of `w` composed with `Rπ_{Y'}* ≅ Rπ_Y* Rj_*`. -/
def schemeSectionsLift (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']}
    (w : schemeSectionsUnit Λ Y' n ⟶ P) : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P :=
  ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _).symm
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _ w ≫
      eqToHom (congrArg (fun q ↦ (R((q)_*⟦Λ⟧)).obj P) (comp_toSpecZ j).symm) ≫
      (rightDerivedLowerStarComp Λ j (toSpecZ Y)).inv.app P)

theorem schemeSectionsCounit_lift (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']}
    (w : schemeSectionsUnit Λ Y' n ⟶ P) :
    schemeSectionsCounit Λ j n (schemeSectionsLift Λ j n w) = w := by
  apply ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _).injective
  rw [homEquiv_schemeSectionsCounit, schemeSectionsLift, Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

theorem schemeSectionsCounit_injective (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']} :
    Function.Injective (schemeSectionsCounit Λ j n (P := P)) := by
  intro v v' hvv
  have h := congrArg (fun z ↦ (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y')).homEquiv _ _ z ≫
    eqToHom (congrArg (fun q ↦ (R((q)_*⟦Λ⟧)).obj P) (comp_toSpecZ j).symm) ≫
      (rightDerivedLowerStarComp Λ j (toSpecZ Y)).inv.app P) hvv
  simp only [homEquiv_schemeSectionsCounit, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Iso.hom_inv_id_app] at h
  exact ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _).injective
    ((cancel_mono (𝟙 _)).1 h)

theorem schemeSectionsLift_counit (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']}
    (v : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) :
    schemeSectionsLift Λ j n (schemeSectionsCounit Λ j n v) = v :=
  schemeSectionsCounit_injective Λ j n (schemeSectionsCounit_lift Λ j n _)

/-- The adjoint step is bijective, with inverse `schemeSectionsCounit`. -/
theorem bijective_schemeSectionsLift (j : Y' ⟶ Y) (n : ℤ) (P : DΛ[Λ, Y']) :
    Function.Bijective (schemeSectionsLift Λ j n (P := P)) :=
  Function.bijective_iff_has_inverse.2 ⟨schemeSectionsCounit Λ j n,
    schemeSectionsCounit_lift Λ j n, schemeSectionsLift_counit Λ j n⟩

/-- **The adjoint step intertwines the actions.** Let `g` and `t` be endomorphisms of `Y'` and
`Y` with `g ≫ j = j ≫ t`, and `β : Lt^* Rj_* ⟶ Rj_* Lg^*` the base change morphism (the mate of
the pullback comparison `Lj^* Lt^* ≅ Lg^* Lj^*`). Then the adjoint step sends
`(v restricted along t) ≫ β ≫ Rj_* e` to `(adjoint step of v restricted along g) ≫ e`. -/
theorem schemeSectionsCounit_action {j : Y' ⟶ Y} {g : Y' ⟶ Y'} {t : Y ⟶ Y} (sq : CommSq g j j t)
    (n : ℤ) {P P' : DΛ[Λ, Y']} (e : L((g)^*⟦Λ⟧).obj P ⟶ P')
    (v : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) :
    schemeSectionsCounit Λ j n (schemeSectionsRestrict Λ t n v ≫
        (mateEquiv (derivedUpperStarLowerStarAdjunction Λ j)
          (derivedUpperStarLowerStarAdjunction Λ j) (pullbackSquareComparison Λ sq).hom).app P ≫
        R((j)_*⟦Λ⟧).map e) =
      schemeSectionsRestrict Λ g n (schemeSectionsCounit Λ j n v) ≫ e :=
  comp_counit_eq_of_restrict (derivedUpperStarLowerStarAdjunction Λ j)
    (pullbackSquareComparison Λ sq) (pullbackSquareComparison Λ sq.flip)
    (pullbackSquareComparison_flip Λ sq) (schemeSectionsRestrict Λ j n)
    (schemeSectionsRestrict Λ t n) (schemeSectionsRestrict Λ g n)
    (schemeSectionsRestrict_comp Λ j n) (schemeSectionsRestrict_comp Λ g n)
    (fun w ↦ schemeSectionsRestrict_restrict_of_comm Λ j sq.flip n w) e v

/-- **The inverse adjoint step intertwines the actions** (`schemeSectionsCounit_action`). -/
theorem schemeSectionsLift_action {j : Y' ⟶ Y} {g : Y' ⟶ Y'} {t : Y ⟶ Y} (sq : CommSq g j j t)
    (n : ℤ) {P P' : DΛ[Λ, Y']} (e : L((g)^*⟦Λ⟧).obj P ⟶ P')
    (w : schemeSectionsUnit Λ Y' n ⟶ P) :
    schemeSectionsLift Λ j n (schemeSectionsRestrict Λ g n w ≫ e) =
      schemeSectionsRestrict Λ t n (schemeSectionsLift Λ j n w) ≫
        (mateEquiv (derivedUpperStarLowerStarAdjunction Λ j)
          (derivedUpperStarLowerStarAdjunction Λ j) (pullbackSquareComparison Λ sq).hom).app P ≫
        R((j)_*⟦Λ⟧).map e := by
  apply schemeSectionsCounit_injective Λ j n
  rw [schemeSectionsCounit_lift, schemeSectionsCounit_action, schemeSectionsCounit_lift]

/-- The adjoint step commutes with precomposition by the pullback of an endomorphism of
`Λ[-n]`. -/
theorem schemeSectionsCounit_precomp (j : Y' ⟶ Y) (n : ℤ)
    (m : specZUnitShift Λ n ⟶ specZUnitShift Λ n) {P : DΛ[Λ, Y']}
    (v : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) :
    schemeSectionsCounit Λ j n (L((toSpecZ Y)^*⟦Λ⟧).map m ≫ v) =
      L((toSpecZ Y')^*⟦Λ⟧).map m ≫ schemeSectionsCounit Λ j n v := by
  rw [schemeSectionsCounit, schemeSectionsCounit, schemeSectionsRestrict_precomp, Category.assoc]

theorem schemeSectionsLift_precomp (j : Y' ⟶ Y) (n : ℤ)
    (m : specZUnitShift Λ n ⟶ specZUnitShift Λ n) {P : DΛ[Λ, Y']}
    (w : schemeSectionsUnit Λ Y' n ⟶ P) :
    schemeSectionsLift Λ j n (L((toSpecZ Y')^*⟦Λ⟧).map m ≫ w) =
      L((toSpecZ Y)^*⟦Λ⟧).map m ≫ schemeSectionsLift Λ j n w := by
  apply schemeSectionsCounit_injective Λ j n
  rw [schemeSectionsCounit_lift, schemeSectionsCounit_precomp, schemeSectionsCounit_lift]

end Adjoint

end Langlands.Henniart.Laumon
