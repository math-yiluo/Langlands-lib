import Langlands.Cohomology.RightDerivedAdditive
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # Shifting right derived functors by an exact sequence on injectives -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category C] [Abelian C] [HasInjectiveResolutions C]
  [Category D] [Abelian D]

/-- An endomorphism of the identity which kills the input but becomes invertible on
injective terms after applying `F` forces vanishing in every degree. -/
theorem isZero_rightDerived_of_annihilator (F : C ⥤ D) [F.Additive] (a : 𝟭 C ⟶ 𝟭 C)
    (ha : ∀ I : C, Injective I → IsIso (F.map (a.app I)))
    (X : C) (hX : a.app X = 0) (n : ℕ) : IsZero ((F.rightDerived n).obj X) := by
  let I := injectiveResolution X
  let f : I.cocomplex ⟶ I.cocomplex := {
    f i := a.app (I.cocomplex.X i)
    comm' i j _ := (a.naturality _).symm }
  have hf : I.ι.f 0 ≫ f.f 0 = a.app X ≫ I.ι.f 0 := a.naturality _
  have : ∀ i, IsIso (((F.mapHomologicalComplex _).map f).f i) :=
    fun i => ha _ (I.injective i)
  have := HomologicalComplex.Hom.isIso_of_components ((F.mapHomologicalComplex _).map f)
  have eq := InjectiveResolution.isoRightDerivedObj_hom_naturality (a.app X) I I f hf F n
  rw [hX, (F.rightDerived n).map_zero, zero_comp, Functor.comp_map] at eq
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (I.isoRightDerivedObj F n).hom,
    ← cancel_mono ((HomologicalComplex.homologyFunctor D _ n).map
      ((F.mapHomologicalComplex _).map f)), Category.id_comp, zero_comp, zero_comp, ← eq]

namespace RightDerivedShift

variable {F B H : C ⥤ D} [F.Additive] [B.Additive] [H.Additive]
  (a : F ⟶ B) (b : B ⟶ H) (w : ∀ X, a.app X ≫ b.app X = 0)
  (h : ∀ I : C, Injective I → (ShortComplex.mk (a.app I) (b.app I) (w I)).ShortExact)

/-- Evaluate the two transformations on a resolution. -/
def sequence {X : C} (I : InjectiveResolution X) : ShortComplex (CochainComplex D ℕ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex a _).app I.cocomplex)
    ((NatTrans.mapHomologicalComplex b _).app I.cocomplex) (by
      apply HomologicalComplex.Hom.ext
      funext n
      exact w _)

omit [HasInjectiveResolutions C] in
include h in
theorem shortExact {X : C} (I : InjectiveResolution X) : (sequence a b w I).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => h _ (I.injective n)

/-- If the middle functor has trivial degree zero at `X`, so does the first. -/
theorem isZero_zero (X : C) (hB : IsZero ((B.rightDerived 0).obj X))
    (hex : ∀ I : C, Injective I → Mono (a.app I)) : IsZero ((F.rightDerived 0).obj X) := by
  let I := injectiveResolution X
  let f := (NatTrans.mapHomologicalComplex a _).app I.cocomplex
  have : Mono (f.f 0) := hex _ (I.injective 0)
  have := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel f 0
    (fun i => Nat.succ_ne_zero i)
  exact IsZero.of_iso (IsZero.of_mono (HomologicalComplex.homologyMap f 0)
    (hB.of_iso (I.isoRightDerivedObj B 0).symm)) (I.isoRightDerivedObj F 0)

/-- The connecting transformation, computed on the chosen injective resolutions. -/
def δ (n : ℕ) : H.rightDerived n ⟶ F.rightDerived (n + 1) where
  app X :=
    let I := injectiveResolution X
    (I.isoRightDerivedObj H n).hom ≫ (shortExact a b w h I).δ n (n + 1) rfl ≫
      (I.isoRightDerivedObj F (n + 1)).inv
  naturality X Y f := by
    let I := injectiveResolution X
    let J := injectiveResolution Y
    let t := InjectiveResolution.desc f J I
    have ht : I.ι.f 0 ≫ t.f 0 = f ≫ J.ι.f 0 := by
      change (I.ι ≫ t).f 0 = _
      rw [InjectiveResolution.desc_commutes, HomologicalComplex.comp_f,
        CochainComplex.single₀_map_f_zero]
    let φ : sequence a b w I ⟶ sequence a b w J :=
      ShortComplex.homMk ((F.mapHomologicalComplex _).map t)
        ((B.mapHomologicalComplex _).map t) ((H.mapHomologicalComplex _).map t)
        (NatTrans.mapHomologicalComplex_naturality a t)
        (NatTrans.mapHomologicalComplex_naturality b t)
    dsimp only
    rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f I J t ht H n,
      Category.assoc, Category.assoc,
      InjectiveResolution.isoRightDerivedObj_inv_naturality f I J t ht F (n+1)]
    have e := congrArg (fun k => (I.isoRightDerivedObj H n).hom ≫ k ≫
      (J.isoRightDerivedObj F (n + 1)).inv)
      (HomologicalComplex.HomologySequence.δ_naturality φ (shortExact a b w h I)
        (shortExact a b w h J) n (n + 1) rfl).symm
    simp only [Category.assoc] at e
    exact e

/-- Restrict along any functor on which the middle term vanishes in the two relevant degrees. -/
def iso {A : Type*} [Category A] (U : A ⥤ C) (n : ℕ)
    (hB : ∀ X : A, IsZero ((B.rightDerived n).obj (U.obj X)))
    (hB' : ∀ X : A, IsZero ((B.rightDerived (n+1)).obj (U.obj X))) :
    U ⋙ H.rightDerived n ≅ U ⋙ F.rightDerived (n+1) := by
  have : ∀ X, IsIso ((Functor.whiskerLeft U (δ a b w h n)).app X) := by
    intro X
    let I := injectiveResolution (U.obj X)
    have := (shortExact a b w h I).isIso_δ n (n+1) rfl
      ((hB X).of_iso (I.isoRightDerivedObj B n).symm)
      ((hB' X).of_iso (I.isoRightDerivedObj B (n+1)).symm)
    change IsIso ((I.isoRightDerivedObj H n).hom ≫
      (shortExact a b w h I).δ n (n+1) rfl ≫ (I.isoRightDerivedObj F (n+1)).inv)
    infer_instance
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft U (δ a b w h n))
  exact asIso (Functor.whiskerLeft U (δ a b w h n))

end RightDerivedShift
end Langlands.Cohomology
