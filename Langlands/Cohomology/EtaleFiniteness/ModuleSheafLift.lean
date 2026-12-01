import Langlands.Cohomology.EtaleFiniteness.ProperStatement
import Langlands.Geometry.EtaleGodement
import Langlands.Geometry.EtaleRestrictionSheafCompose
import WeilConjectures.ConstructibleSheaf.Pullback
import WeilConjectures.SixFunctors.LowerShriek.OpenImmersion.Defs
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf
import WeilConjectures.Mathlib.AlgebraicGeometry.Sites.EtalePoint
import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.Defs
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Stalk
import WeilConjectures.SixFunctors.Etale.ForgetModuleCohomology
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.SetLocallyConstant
import WeilConjectures.AlgebraicGeometry.FiniteLocalAbelianForget
import WeilConjectures.AlgebraicGeometry.KilledSheafModuleLift
import WeilConjectures.ConstructibleSheaf.OfForget
import WeilConjectures.ConstructibleSheaf.Monoidal
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Sheaves of modules on the small étale site as abelian sheaves one universe up

For a commutative ring `R : Type u` and a scheme `X : Scheme.{u}`, a sheaf of `R`-modules `T` on
the small étale site gives an abelian sheaf `moduleLiftSheaf T` valued in `AddCommGrpCat.{u + 1}`:
forget the `R`-module structure and lift the values one universe up along `moduleLiftFunctor R`.
The weil-conjectures package states its étale cohomology results for abelian sheaves in this
universe.

When `T` is finite locally constant (`IsFiniteLocallyConstantEtaleSheaf`) and `X` is
quasi-compact, `moduleLiftSheaf T` is the underlying abelian sheaf of a constructible sheaf of
modules over the finite ring `ℤ/N` for some positive `N`.

## Main definitions and statements

- `Langlands.Cohomology.moduleLiftFunctor`: `forget₂ (ModuleCat R) AddCommGrpCat ⋙
  AddCommGrpCat.uliftFunctor`, with `HasSheafCompose` and `PreservesSheafification` instances on
  small étale sites.
- `Langlands.Cohomology.moduleLiftSheaf`: the abelian sheaf underlying `T`.
- `Langlands.Cohomology.upperStarModuleLiftSheafIso`,
  `Langlands.Cohomology.sheafFiberModuleLiftSheafIso`: pullback and stalks of `moduleLiftSheaf T`
  where `T` is constant.
- `Langlands.Cohomology.moduleLiftSheaf_properties`: for finite locally constant `T` on a
  quasi-compact `X`, `moduleLiftSheaf T` is killed by a positive integer, is locally constant, and
  has finite stalks at geometric points with algebraically closed residue field.
- `Langlands.Cohomology.exists_isConstructibleSheaf_moduleLiftSheaf`: it is the underlying abelian
  sheaf of a constructible sheaf of `ULift (ZMod N)`-modules.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open Langlands.Geometry

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

variable (R : Type u) [CommRing R]

/-- Forgetting the `R`-module structure and lifting the values to the universe `u + 1`. -/
abbrev moduleLiftFunctor : ModuleCat.{u} R ⥤ AddCommGrpCat.{u + 1} :=
  forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Composing a sheaf of `R`-modules on a small étale site with `moduleLiftFunctor R` gives a
sheaf: a presheaf of abelian groups is a sheaf if its underlying presheaf of sets is, and lifting
a sheaf of sets to a higher universe gives a sheaf. -/
theorem isSheaf_comp_moduleLiftFunctor {Y : Scheme.{u}} (P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} R)
    (hP : Presheaf.IsSheaf Y.smallEtaleTopology P) :
    Presheaf.IsSheaf Y.smallEtaleTopology (P ⋙ moduleLiftFunctor R) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (s := CategoryTheory.forget AddCommGrpCat.{u + 1})]
  have h1 : Presheaf.IsSheaf Y.smallEtaleTopology
      (P ⋙ CategoryTheory.forget (ModuleCat.{u} R)) :=
    GrothendieckTopology.HasSheafCompose.isSheaf _ hP
  rw [isSheaf_iff_isSheaf_of_type] at h1 ⊢
  exact Presieve.isSheaf_iso _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))
    (Presieve.isSheaf_comp_uliftFunctor _ h1)

/-- Composing with `moduleLiftFunctor R` gives an abelian sheaf on the small étale site. This
instance uses the sheaf condition on underlying sets (`isSheaf_comp_moduleLiftFunctor`). -/
instance hasSheafCompose_moduleLiftFunctor (Y : Scheme.{u}) :
    Y.smallEtaleTopology.HasSheafCompose (moduleLiftFunctor R) where
  isSheaf P hP := isSheaf_comp_moduleLiftFunctor R P hP

variable {R}

/-- `moduleLiftFunctor R` preserves locally injective morphisms of presheaves: it is injective on
underlying sets. -/
instance isLocallyInjective_whiskerRight_moduleLiftFunctor {Y : Scheme.{u}}
    {P Q : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} R} (f : P ⟶ Q)
    [Presheaf.IsLocallyInjective Y.smallEtaleTopology f] :
    Presheaf.IsLocallyInjective Y.smallEtaleTopology
      (Functor.whiskerRight f (moduleLiftFunctor R)) where
  equalizerSieve_mem {V} x y h := by
    have := Presheaf.equalizerSieve_mem Y.smallEtaleTopology f (ULift.down x) (ULift.down y)
      (by exact congrArg ULift.down h)
    convert this using 1
    ext W g
    simp only [Presheaf.equalizerSieve_apply]
    exact ULift.ext_iff

/-- `moduleLiftFunctor R` preserves locally surjective morphisms of presheaves: it is the
identity on underlying sets up to `ULift`. -/
instance isLocallySurjective_whiskerRight_moduleLiftFunctor {Y : Scheme.{u}}
    {P Q : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} R} (f : P ⟶ Q)
    [Presheaf.IsLocallySurjective Y.smallEtaleTopology f] :
    Presheaf.IsLocallySurjective Y.smallEtaleTopology
      (Functor.whiskerRight f (moduleLiftFunctor R)) where
  imageSieve_mem {V} s := by
    convert Presheaf.imageSieve_mem Y.smallEtaleTopology f (U := op V) (ULift.down s) using 1
    ext W g
    simp only [Presheaf.imageSieve_apply]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨ULift.down t, by exact congrArg ULift.down ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨ULift.up t, ULift.ext ht⟩

/-- `moduleLiftFunctor R` commutes with sheafification on small étale sites: on both sides the
morphisms inverted by sheafification are the locally bijective ones. -/
instance preservesSheafification_moduleLiftFunctor (Y : Scheme.{u}) :
    Y.smallEtaleTopology.PreservesSheafification (moduleLiftFunctor R) where
  le P Q f hf := by
    change Y.smallEtaleTopology.W (Functor.whiskerRight f _)
    have := hf.isLocallyInjective
    have := hf.isLocallySurjective
    exact GrothendieckTopology.W_of_isLocallyBijective _ _

section Lift

open Scheme

variable {X : Scheme.{u}}

/-- The abelian sheaf, with values one universe up, underlying a sheaf of `R`-modules on the
small étale site. -/
abbrev moduleLiftSheaf (T : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (sheafCompose X.smallEtaleTopology (moduleLiftFunctor R)).obj T

/-- If the restriction of `T` to an étale `U ⟶ X` is constant with value `M`, the pullback of
the underlying abelian sheaf of `T` to `U` is constant with value the underlying group of `M`. -/
def upperStarModuleLiftSheafIso (T : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (U : X.Etale) (M : ModuleCat.{u} R)
    (e : haveI : Etale U.hom := U.prop
      (EtalePullback.restriction U.hom (ModuleCat.{u} R)).obj T ≅
        (constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} R)).obj M) :
    (Etale.upperStar AddCommGrpCat.{u + 1} U.hom).obj (moduleLiftSheaf T) ≅
      (constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        ((moduleLiftFunctor R).obj M) :=
  (Etale.upperStarIsoLocalizationRestriction AddCommGrpCat.{u + 1} U.hom U.prop).app _ ≪≫
    (sheafCompose U.left.smallEtaleTopology (moduleLiftFunctor R)).mapIso e ≪≫
    (constantCommuteCompose U.left.smallEtaleTopology (moduleLiftFunctor R)).app M

/-- The stalk of the underlying abelian sheaf of `T` at a geometric point factoring through an
étale `U ⟶ X` on which `T` is constant with value `M`. -/
def sheafFiberModuleLiftSheafIso (T : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (U : X.Etale) (M : ModuleCat.{u} R)
    (e : haveI : Etale U.hom := U.prop
      (EtalePullback.restriction U.hom (ModuleCat.{u} R)).obj T ≅
        (constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} R)).obj M)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ U.left) :
    ((pointSmallEtale (t ≫ U.hom)).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
        (moduleLiftSheaf T) ≅ (moduleLiftFunctor R).obj M := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  exact ((Etale.upperStarCompSheafFiberIso AddCommGrpCat.{u + 1} U.hom t).app _).symm ≪≫
    (pointSmallEtale t).sheafFiber.mapIso (upperStarModuleLiftSheafIso T U M e) ≪≫
    (pointSmallEtale t).sheafFiberConstantSheafIso _

/-- `N` kills the lift of a finite module `M` whose cardinality divides `N`. -/
theorem nsmul_id_moduleLiftFunctor_obj_eq_zero (M : ModuleCat.{u} R) [Finite M] {N : ℕ}
    (h : Nat.card M ∣ N) : N • 𝟙 ((moduleLiftFunctor R).obj M) = 0 := by
  obtain ⟨k, rfl⟩ := h
  ext ⟨m⟩
  change ULift.up ((Nat.card M * k) • m) = ULift.up 0
  congr 1
  rw [mul_nsmul]
  exact (congrArg (k • ·) (card_nsmul_eq_zero' (G := M) (x := m))).trans (nsmul_zero k)

/-- Being killed by `N` is invariant under isomorphism of abelian groups. -/
theorem nsmul_id_eq_zero_of_iso {A B : AddCommGrpCat.{u + 1}} (e : A ≅ B) {N : ℕ}
    (h : N • 𝟙 B = 0) : N • 𝟙 A = 0 := by
  rw [← cancel_mono e.hom, zero_comp, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id e.hom, ← Preadditive.comp_nsmul, h, comp_zero]

/-- The underlying abelian sheaf of a finite locally constant sheaf of `R`-modules on a
quasi-compact scheme is killed by a positive integer, locally constant, and has finite stalks at
geometric points. -/
theorem moduleLiftSheaf_properties [CompactSpace X] (T : EtaleDerivedSections.ModuleSheaf X R)
    (hT : IsFiniteLocallyConstantEtaleSheaf T) :
    ∃ N : ℕ, N ≠ 0 ∧ N • 𝟙 (moduleLiftSheaf T) = 0 ∧
      IsLocallyConstantSheaf (moduleLiftSheaf T) ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X),
        Finite (((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
          (moduleLiftSheaf T)) := by
  classical
  choose U M hx hfin e using hT
  have hstalk (x : X) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
      (hs : s default ∈ Set.range (U x).hom.base) :
      Nonempty (((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
        (moduleLiftSheaf T) ≅ (moduleLiftFunctor R).obj (M x)) := by
    obtain ⟨y, hy⟩ := hs
    have : Etale (U x).hom := (U x).prop
    obtain ⟨t, ht, -⟩ := exists_fac_of_etale_of_isSepClosed (U x).hom s y hy
    obtain ⟨ex⟩ := e x
    subst ht
    exact ⟨sheafFiberModuleLiftSheafIso T (U x) (M x) ex t⟩
  -- a finite subfamily of the trivializing étale maps covers `X`
  have hopen (x : X) : IsOpen (Set.range (U x).hom.base) := by
    have : Etale (U x).hom := (U x).prop
    exact (U x).hom.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (U x).hom.base)
    hopen (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩)
  let N := ∏ x ∈ t, Nat.card (M x)
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦
    have : Finite (M x) := hfin x
    Nat.card_pos.ne'
  refine ⟨N, hN0, ?_, ?_, ?_⟩
  · apply Scheme.sheafHom_ext_of_sheafFiber_map_algClosurePoint
    intro z
    let s := X.algClosurePoint z
    have : ((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u + 1})).Additive :=
      (pointSmallEtale s).sheafFiber_additive
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
    obtain ⟨x, hxt, hxs⟩ : ∃ x ∈ t, s default ∈ Set.range (U x).hom.base := by
      simpa using ht (Set.mem_univ (s default))
    obtain ⟨ex⟩ := hstalk x _ s hxs
    have : Finite (M x) := hfin x
    exact nsmul_id_eq_zero_of_iso ex
      (nsmul_id_moduleLiftFunctor_obj_eq_zero (M x) (Finset.dvd_prod_of_mem _ hxt))
  · let 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage X :=
      { I₀ := X
        X x := (U x).left
        f x := (U x).hom
        mem₀ := by
          exact (presieve₀_mem_precoverage_iff _).mpr ⟨fun x ↦ ⟨x, hx x⟩, fun x ↦ (U x).prop⟩ }
    refine ⟨⟨⟨𝒰, fun x ↦ ?_⟩⟩⟩
    rw [Scheme.isConstant_over_iff_upperStar]
    obtain ⟨ex⟩ := e x
    exact Sheaf.isConstant_of_iso _ (upperStarModuleLiftSheafIso T (U x) (M x) ex)
  · intro Ω _ _ s
    obtain ⟨ex⟩ := hstalk (s default) Ω s (hx _)
    have : Finite (M (s default)) := hfin _
    have : Finite ((moduleLiftFunctor R).obj (M (s default))) :=
      Finite.of_equiv (M (s default)) Equiv.ulift.symm
    exact Finite.of_equiv _ ex.symm.addCommGroupIsoToAddEquiv.toEquiv

/-- **A finite locally constant sheaf of `R`-modules on a quasi-compact scheme has, as underlying
abelian sheaf, the underlying abelian sheaf of a constructible sheaf of modules over a finite
ring.** The ring is `ℤ/N` for a positive integer `N` killing the sheaf. -/
theorem exists_isConstructibleSheaf_moduleLiftSheaf [CompactSpace X]
    (T : EtaleDerivedSections.ModuleSheaf X R) (hT : IsFiniteLocallyConstantEtaleSheaf T) :
    ∃ (N : ℕ) (_ : NeZero N)
      (C : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N)))),
      Scheme.IsConstructibleSheaf C ∧
        Nonempty ((Etale.sheafForget₂ (ULift.{u + 1} (ZMod N)) X).obj C ≅ moduleLiftSheaf T) := by
  obtain ⟨N, hN0, hN, hloc, hstalk⟩ := moduleLiftSheaf_properties T hT
  have : NeZero N := ⟨hN0⟩
  obtain ⟨C, ⟨eC⟩⟩ := exists_module_sheaf_of_nsmul_id_eq_zero X N (moduleLiftSheaf T) hN
  have hflc := (Scheme.finite_local_abelian_forget_iff (moduleLiftSheaf T)).mpr ⟨hloc, hstalk⟩
  have hflc' : Scheme.IsFiniteLocallyConstantSheafOfTypes
      ((sheafCompose _ (CategoryTheory.forget
        (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N))))).obj C) :=
    Scheme.IsFiniteLocallyConstantSheafOfTypes.of_iso
      ((sheafCompose _ (CategoryTheory.forget AddCommGrpCat.{u + 1})).mapIso eC).symm hflc
  exact ⟨N, ⟨hN0⟩, C, (Scheme.IsFiniteLocallyConstantSheaf.of_forget C hflc').isConstructibleSheaf,
    ⟨eC⟩⟩

end Lift

end Langlands.Cohomology
