import Langlands.Geometry.LambdaAdicWeilSheafInputs

/-!
# The trivialization of the absolute Frobenius at a geometric point

Let `Y` be a scheme of characteristic `p`, `F_Y` its absolute `pⁿ`-power Frobenius,
`Fr : Y ⟶ Y` and `Fj = F_Y ≫ Fr`. Let `Ω` be a separably closed field of characteristic `p`, `σ`
an endomorphism of `Spec Ω` with `F_Ω ≫ σ = 𝟙`, and `y : Spec Ω ⟶ Y` a point with `y = y ≫ Fj`
and `y ≫ Fr = σ ≫ y`. The module compares, on module objects over a commutative condensed ring
`Λ`, the composite `y^* = (y ≫ Fj)^* ≅ Fj^* ⋙ y^* ≅ Fr^* ⋙ y^*` (the second map is `y^*` of the
trivialization `κ : F_Y^* ≅ 𝟭` of the absolute Frobenius, `upperStarIterateFrobeniusIso`) with
the trivialization `τ : σ^* ≅ 𝟭` of `upperStarIsoIdOfIsSepClosed`:
`τ⁻¹`, `σ^* y^* ≅ (σ ≫ y)^* = (y ≫ Fr)^* ≅ Fr^* ⋙ y^*` (`fixedPoint_frobeniusPullback`).

## Main results

- `upperStarComp_frobenius_eq_galois`: the abstract comparison, for trivializations `κ_Y`,
  `κ_S` of absolute Frobenii compatible with `x^*` and `τ` inverse to `κ_S` along
  `F_S ≫ σ = 𝟙`; the package provides these compatibilities
  (`upperStarComp_hom_comp_whiskerRight_upperStarIterateFrobeniusIso_hom`,
  `upperStarIterateFrobeniusIso_comp_upperStarIsoIdOfIsSepClosed`).
- `fixedPoint_frobeniusPullback` and `fixedPoint_frobeniusPullback_of_eq` (for an isomorphism
  `Fj^* ≅ Fr^*` given by an equation with the composite above).
- `iterateFrobenius_comp_specGeometricFrobenius_pow`: on `Spec k̄`, the absolute
  `|k|ʲ`-power Frobenius followed by `σʲ` is the identity.

## Implementation notes

The statements are for an arbitrary commutative ring object `Λ`; the monoidal structure on
condensed abelian groups of the package's signatures is made a local instance of high priority so
that the binders `[MonObj Λ]` refer to it.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj
-- The ring objects `Λ` below are ring objects for the monoidal structure of the package's
-- signatures.
attribute [local instance 20000] GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
-- The unit comparisons of the pullbacks are those of `ProEtale.CondensedRing.monoidal_upperStar`.
attribute [-instance] ModuleRingedComparison.internalPullMonoidal

section Galois

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Transport of the composition isomorphism along an equality of the first morphism. -/
theorem eqToHom_comp_upperStarComp_hom_app {S T Y : Scheme.{u}} {a a' : S ⟶ T} (e : a = a')
    (b : T ⟶ Y)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    eqToHom (congrArg (fun s ↦ (s ≫ b)^*⟦Λ⟧.obj M) e) ≫ (upperStarComp Λ a' b).hom.app M =
      (upperStarComp Λ a b).hom.app M ≫
        eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj ((b)^*⟦Λ⟧.obj M)) e) := by
  subst e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of the inverse composition isomorphism along an equality of the first morphism. -/
theorem eqToHom_comp_upperStarComp_inv_app {S T Y : Scheme.{u}} {a a' : S ⟶ T} (e : a = a')
    (b : T ⟶ Y)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj ((b)^*⟦Λ⟧.obj M)) e) ≫
        (upperStarComp Λ a' b).inv.app M =
      (upperStarComp Λ a b).inv.app M ≫ eqToHom (congrArg (fun s ↦ (s ≫ b)^*⟦Λ⟧.obj M) e) := by
  subst e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of the composition isomorphism along an equality of the second morphism. -/
theorem upperStarComp_hom_app_comp_map_eqToHom {S T Y : Scheme.{u}} (a : S ⟶ T) {b b' : T ⟶ Y}
    (e : b = b')
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    (upperStarComp Λ a b).hom.app M ≫
        (a)^*⟦Λ⟧.map (eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj M) e)) =
      eqToHom (congrArg (fun s ↦ (a ≫ s)^*⟦Λ⟧.obj M) e) ≫ (upperStarComp Λ a b').hom.app M := by
  subst e
  simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- **The absolute Frobenius at a geometric point.** Let `x : S ⟶ Y`, `F_Y`, `F_S` absolute
Frobenii with `x ≫ F_Y = F_S ≫ x` and trivializations `κ_Y`, `κ_S` compatible with `x^*`, and
`σ` an endomorphism of `S` with `F_S ≫ σ = 𝟙` and a trivialization `τ : σ^* ≅ 𝟭` inverse to
`κ_S` in the sense of `hinv`. For `Fr : Y ⟶ Y` with `σ ≫ x = x ≫ Fr` and `x = x ≫ F_Y ≫ Fr`,
the identification `x^* M = (x ≫ F_Y ≫ Fr)^* M ≅ x^* F_Y^* Fr^* M ≅ x^* Fr^* M` through `κ_Y` is
the identification `x^* M ≅ σ^* x^* M ≅ (σ ≫ x)^* M = (x ≫ Fr)^* M ≅ x^* Fr^* M` through `τ`. -/
theorem upperStarComp_frobenius_eq_galois {S Y : Scheme.{u}} (x : S ⟶ Y) (FY Fr : Y ⟶ Y)
    (FS σ : S ⟶ S) (κY : (FY)^*⟦Λ⟧ ≅ 𝟭 _) (κS : (FS)^*⟦Λ⟧ ≅ 𝟭 _) (τ : (σ)^*⟦Λ⟧ ≅ 𝟭 _)
    (hxF : x ≫ FY = FS ≫ x)
    (hnat : (upperStarComp Λ x FY).hom ≫ Functor.whiskerRight κY.hom (x)^*⟦Λ⟧ ≫
        (Functor.leftUnitor _).hom =
      (upperStarCongr Λ hxF).hom ≫ (upperStarComp Λ FS x).hom ≫
        Functor.whiskerLeft (x)^*⟦Λ⟧ κS.hom ≫ (Functor.rightUnitor _).hom)
    (hFσ : FS ≫ σ = 𝟙 S)
    (hinv : ∀ N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
        (condensedRingObj Λ S),
      (upperStarId Λ S).inv.app N ≫ eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj N) hFσ.symm) ≫
        (upperStarComp Λ FS σ).hom.app N ≫ (FS)^*⟦Λ⟧.map (τ.hom.app N) ≫ κS.hom.app N = 𝟙 N)
    (h : σ ≫ x = x ≫ Fr) (hfix : x = x ≫ FY ≫ Fr)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj M) hfix) ≫
        (upperStarComp Λ x (FY ≫ Fr)).hom.app M ≫
        (x)^*⟦Λ⟧.map ((upperStarComp Λ FY Fr).hom.app M ≫ κY.hom.app ((Fr)^*⟦Λ⟧.obj M)) =
      τ.inv.app ((x)^*⟦Λ⟧.obj M) ≫ (upperStarComp Λ σ x).inv.app M ≫
        eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj M) h) ≫ (upperStarComp Λ x Fr).hom.app M := by
  have h1 : (upperStarComp Λ x FY).hom.app ((Fr)^*⟦Λ⟧.obj M) ≫
        (x)^*⟦Λ⟧.map (κY.hom.app ((Fr)^*⟦Λ⟧.obj M)) =
      (upperStarCongr Λ hxF).hom.app ((Fr)^*⟦Λ⟧.obj M) ≫
        (upperStarComp Λ FS x).hom.app ((Fr)^*⟦Λ⟧.obj M) ≫
        κS.hom.app ((x)^*⟦Λ⟧.obj ((Fr)^*⟦Λ⟧.obj M)) := by
    have := congrArg (fun α ↦ α.app ((Fr)^*⟦Λ⟧.obj M)) hnat
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.id_obj] at this
    exact this
  have A1 := upperStarComp_hom_app_comp_upperStarComp_hom_app Λ x FY Fr M
  have A2 := upperStarComp_hom_app_comp_upperStarComp_hom_app Λ FS x Fr M
  have A3 := upperStarComp_hom_app_comp_upperStarComp_hom_app Λ FS σ x M
  have hτ : τ.inv.app ((x)^*⟦Λ⟧.obj M) = (upperStarId Λ S).inv.app ((x)^*⟦Λ⟧.obj M) ≫
      eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj ((x)^*⟦Λ⟧.obj M)) hFσ.symm) ≫
        (upperStarComp Λ FS σ).hom.app ((x)^*⟦Λ⟧.obj M) ≫
        κS.hom.app ((σ)^*⟦Λ⟧.obj ((x)^*⟦Λ⟧.obj M)) := by
    have key : ((upperStarId Λ S).inv.app ((x)^*⟦Λ⟧.obj M) ≫
        eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj ((x)^*⟦Λ⟧.obj M)) hFσ.symm) ≫
          (upperStarComp Λ FS σ).hom.app ((x)^*⟦Λ⟧.obj M) ≫
          κS.hom.app ((σ)^*⟦Λ⟧.obj ((x)^*⟦Λ⟧.obj M))) ≫ τ.hom.app ((x)^*⟦Λ⟧.obj M) =
        𝟙 _ := by
      have hn := κS.hom.naturality (τ.hom.app ((x)^*⟦Λ⟧.obj M))
      simp only [Functor.id_map] at hn
      simp only [Category.assoc, ← hn]
      exact hinv _
    exact (((τ.app _).comp_hom_eq_id).1 key).symm
  have hid := congrArg (fun e ↦ e.hom.app M) (upperStarComp_id_left Λ x)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    Category.id_comp, upperStarCongr_hom_app] at hid
  have A1' : (upperStarComp Λ x (FY ≫ Fr)).hom.app M ≫
        (x)^*⟦Λ⟧.map ((upperStarComp Λ FY Fr).hom.app M) =
      (upperStarCongr Λ (Category.assoc x FY Fr)).inv.app M ≫
        (upperStarComp Λ (x ≫ FY) Fr).hom.app M ≫
        (upperStarComp Λ x FY).hom.app ((Fr)^*⟦Λ⟧.obj M) := by
    rw [A1, Iso.inv_hom_id_app_assoc]
  have A3' : (upperStarComp Λ FS σ).hom.app ((x)^*⟦Λ⟧.obj M) ≫
        (FS)^*⟦Λ⟧.map ((upperStarComp Λ σ x).inv.app M) =
      (upperStarComp Λ (FS ≫ σ) x).inv.app M ≫
        (upperStarCongr Λ (Category.assoc FS σ x)).hom.app M ≫
        (upperStarComp Λ FS (σ ≫ x)).hom.app M := by
    rw [← cancel_epi ((upperStarComp Λ (FS ≫ σ) x).hom.app M), reassoc_of% A3,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hk := κS.hom.naturality ((upperStarComp Λ σ x).inv.app M ≫
    eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj M) h))
  simp only [Functor.id_map, Functor.map_comp] at hk
  have hk2 : (FS)^*⟦Λ⟧.map ((upperStarComp Λ x Fr).hom.app M) ≫
      κS.hom.app ((x)^*⟦Λ⟧.obj ((Fr)^*⟦Λ⟧.obj M)) =
        κS.hom.app ((x ≫ Fr)^*⟦Λ⟧.obj M) ≫ (upperStarComp Λ x Fr).hom.app M :=
    κS.hom.naturality ((upperStarComp Λ x Fr).hom.app M)
  rw [Functor.map_comp, reassoc_of% A1', h1, hτ]
  simp only [Category.assoc]
  rw [← reassoc_of% hk, reassoc_of% A3', upperStarCongr_hom_app, upperStarCongr_hom_app]
  have hid' : (upperStarId Λ S).inv.app ((x)^*⟦Λ⟧.obj M) ≫
      (upperStarComp Λ (𝟙 S) x).inv.app M =
        eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj M) (Category.id_comp x).symm) := by
    have hid2 : (upperStarId Λ S).inv.app ((x)^*⟦Λ⟧.obj M) =
        eqToHom (congrArg (fun s ↦ (s)^*⟦Λ⟧.obj M) (Category.id_comp x).symm) ≫
          (upperStarComp Λ (𝟙 S) x).hom.app M := by
      rw [hid, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hid2, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [← reassoc_of% (eqToHom_comp_upperStarComp_hom_app Λ hxF Fr M),
    reassoc_of% A2, hk2,
    reassoc_of% (eqToHom_comp_upperStarComp_inv_app Λ hFσ.symm x M), reassoc_of% hid',
    reassoc_of% (upperStarComp_hom_app_comp_map_eqToHom Λ FS h M)]
  simp only [CondensedRing.upperStarCongr, eqToIso.hom, eqToIso.inv, eqToHom_app,
    eqToHom_trans_assoc]

/-- At a point `y` with `y = y ≫ f`, the identification `y^* = (y ≫ f)^*`, the composition
isomorphism and `y^*` of the congruence `f^* ≅ g^*` for `f = g` is the identification
`y^* = (y ≫ g)^*` followed by the composition isomorphism. -/
theorem eqToHom_comp_upperStarComp_hom_app_comp_map_upperStarCongr {S Y : Scheme.{u}}
    (y : S ⟶ Y) {f g : Y ⟶ Y} (h : f = g) (hf : y = y ≫ f) (hg : y = y ≫ g)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj M) hf) ≫ (upperStarComp Λ y f).hom.app M ≫
        (y)^*⟦Λ⟧.map ((CondensedRing.upperStarCongr Λ h).hom.app M) =
      eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj M) hg) ≫ (upperStarComp Λ y g).hom.app M := by
  rw [upperStarCongr_hom_app Λ h M, upperStarComp_hom_app_comp_map_eqToHom Λ y h M,
    eqToHom_trans_assoc]

/-- The components of `upperStarCongr ≪≫ upperStarComp ≪≫ isoWhiskerLeft κ ≪≫ rightUnitor`. -/
theorem upperStarCongr_trans_upperStarComp_trans_hom_app {X : Scheme.{u}} {f : X ⟶ X}
    (a b : X ⟶ X) (h : f = a ≫ b) (κ : (a)^*⟦Λ⟧ ≅ 𝟭 _)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    (CondensedRing.upperStarCongr Λ h ≪≫ upperStarComp Λ a b ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
        Functor.rightUnitor _).hom.app M =
      (CondensedRing.upperStarCongr Λ h).hom.app M ≫ (upperStarComp Λ a b).hom.app M ≫
        κ.hom.app ((b)^*⟦Λ⟧.obj M) := by
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
  exact congrArg (fun t ↦ _ ≫ _ ≫ t) (Category.comp_id _)

/-- **The Frobenius pullback at a fixed geometric point.** Let `F_Y` be the absolute `pⁿ`-power
Frobenius of `Y`, `Fr : Y ⟶ Y`, `Fj = F_Y ≫ Fr`, `Ω` a separably closed field of characteristic
`p`, `σ` an endomorphism of `Spec Ω` with `F_Ω ≫ σ = 𝟙`, and `y : Spec Ω ⟶ Y` a point with
`y = y ≫ Fj` and `y ≫ Fr = σ ≫ y`. Then the identification `y^* M = (y ≫ Fj)^* M ≅ y^* Fj^* M`
followed by `y^*` of `Fj^* = (F_Y ≫ Fr)^* ≅ Fr^* ⋙ F_Y^* ≅ Fr^*` (the trivialization of `F_Y^*`) is
the trivialization `y^* M ≅ σ^* y^* M` of `upperStarIsoIdOfIsSepClosed`, the composition
isomorphism and `(σ ≫ y)^* M = (y ≫ Fr)^* M ≅ y^* Fr^* M`. -/
@[reassoc]
theorem fixedPoint_frobeniusPullback {Y : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) (Fr Fj : Y ⟶ Y) (hFr : Fj = Y.iterateFrobenius hp hY n ≫ Fr)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (hΩ : (p : Γ(Spec (.of Ω), ⊤)) = 0)
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (hσ : (Spec (.of Ω)).iterateFrobenius hp hΩ n ≫ σ = 𝟙 _)
    (y : Spec (.of Ω) ⟶ Y) (hfix : y = y ≫ Fj) (hy : y ≫ Fr = σ ≫ y)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj M) hfix) ≫ (upperStarComp Λ y Fj).hom.app M ≫
        (y)^*⟦Λ⟧.map ((CondensedRing.upperStarCongr Λ hFr ≪≫
          upperStarComp Λ (Y.iterateFrobenius hp hY n) Fr ≪≫
          Functor.isoWhiskerLeft _ (upperStarIterateFrobeniusIso Λ hp hY n) ≪≫
          Functor.rightUnitor _).hom.app M) =
      (upperStarIsoIdOfIsSepClosed (Ω := Ω) Λ σ).inv.app ((y)^*⟦Λ⟧.obj M) ≫
        (upperStarComp Λ σ y).inv.app M ≫
        eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj M) hy.symm) ≫ (upperStarComp Λ y Fr).hom.app M := by
  have hfix' : y = y ≫ Y.iterateFrobenius hp hY n ≫ Fr := by
    rw [← hFr]
    exact hfix
  have hc := eqToHom_comp_upperStarComp_hom_app_comp_map_upperStarCongr Λ y hFr hfix hfix' M
  have hG := upperStarComp_frobenius_eq_galois Λ y (Y.iterateFrobenius hp hY n) Fr
    ((Spec (.of Ω)).iterateFrobenius hp hΩ n) σ (upperStarIterateFrobeniusIso Λ hp hY n)
    (upperStarIterateFrobeniusIso Λ hp hΩ n) (upperStarIsoIdOfIsSepClosed (Ω := Ω) Λ σ)
    (Scheme.comp_iterateFrobenius hp y hY hΩ n)
    (upperStarComp_hom_comp_whiskerRight_upperStarIterateFrobeniusIso_hom Λ hp hY hΩ n y)
    hσ (upperStarIterateFrobeniusIso_comp_upperStarIsoIdOfIsSepClosed (Ω := Ω) Λ hp hΩ n σ hσ)
    hy.symm hfix' M
  rw [upperStarCongr_trans_upperStarComp_trans_hom_app, Functor.map_comp, reassoc_of% hc]
  exact hG

/-- `fixedPoint_frobeniusPullback` for an isomorphism `φ : Fj^* ≅ Fr^*` equal to the composite
`Fj^* = (F_Y ≫ Fr)^* ≅ Fr^* ⋙ F_Y^* ≅ Fr^*`. -/
@[reassoc]
theorem fixedPoint_frobeniusPullback_of_eq {Y : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) (Fr Fj : Y ⟶ Y) (hFr : Fj = Y.iterateFrobenius hp hY n ≫ Fr)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (hΩ : (p : Γ(Spec (.of Ω), ⊤)) = 0)
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (hσ : (Spec (.of Ω)).iterateFrobenius hp hΩ n ≫ σ = 𝟙 _)
    (y : Spec (.of Ω) ⟶ Y) (hfix : y = y ≫ Fj) (hy : y ≫ Fr = σ ≫ y)
    (φ : (Fj)^*⟦Λ⟧ ≅ (Fr)^*⟦Λ⟧)
    (hφ : φ = CondensedRing.upperStarCongr Λ hFr ≪≫
      upperStarComp Λ (Y.iterateFrobenius hp hY n) Fr ≪≫
      Functor.isoWhiskerLeft _ (upperStarIterateFrobeniusIso Λ hp hY n) ≪≫ Functor.rightUnitor _)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj M) hfix) ≫ (upperStarComp Λ y Fj).hom.app M ≫
        (y)^*⟦Λ⟧.map (φ.hom.app M) =
      (upperStarIsoIdOfIsSepClosed (Ω := Ω) Λ σ).inv.app ((y)^*⟦Λ⟧.obj M) ≫
        (upperStarComp Λ σ y).inv.app M ≫
        eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj M) hy.symm) ≫ (upperStarComp Λ y Fr).hom.app M := by
  subst hφ
  exact fixedPoint_frobeniusPullback Λ hp hY n Fr Fj hFr hΩ σ hσ y hfix hy M

end Galois

section Point

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime]

omit [Finite k] in
variable (k) in
/-- The characteristic of `k` vanishes on `Spec k̄`. -/
theorem isOfCharacteristic_specAlgebraicClosure :
    (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0 :=
  Scheme.isOfCharacteristic_Spec ringChar_cast_algebraicClosure

variable (k) in
/-- The absolute `|k|ʲ`-power Frobenius of `Spec k̄` followed by `σʲ` is the identity: it is the
inverse `Spec (z ↦ z ^ (|k|ʲ))` of `σʲ`. -/
theorem iterateFrobenius_comp_specGeometricFrobenius_pow (j : ℕ) :
    (Spec (.of (AlgebraicClosure k))).iterateFrobenius (FiniteField.ringChar_prime k)
        (isOfCharacteristic_specAlgebraicClosure k)
        (FiniteField.frobeniusExponent k * j) ≫ (specGeometricFrobenius k ^ j).asIso.hom =
      𝟙 _ := by
  have h1 : (Spec (.of (AlgebraicClosure k))).iterateFrobenius (FiniteField.ringChar_prime k)
        (isOfCharacteristic_specAlgebraicClosure k)
        (FiniteField.frobeniusExponent k) ≫ (specGeometricFrobenius k).asIso.hom = 𝟙 _ := by
    rw [← specGeometricFrobenius_inv_eq_iterateFrobenius k (FiniteField.ringChar_prime k)
      (isOfCharacteristic_specAlgebraicClosure k), Iso.inv_hom_id]
  induction j with
  | zero =>
    rw [Nat.mul_zero, Scheme.iterateFrobenius_zero, Category.id_comp]
    rfl
  | succ j ih =>
    rw [Nat.mul_succ, Scheme.iterateFrobenius_add, pow_succ, Aut.mul_asIso, Iso.trans_hom,
      Category.assoc, reassoc_of% h1, ih]

end Point

end Langlands.Geometry.LambdaAdicWeilSheaf
