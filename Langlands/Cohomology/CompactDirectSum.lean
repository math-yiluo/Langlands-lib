import Langlands.Sheaf.LocallyFiniteSum
import Langlands.Cohomology.CompactSpaceAcyclicity
import Langlands.Cohomology.AcyclicResolution.ComparisonProof
import Langlands.Algebra.FinsuppHomology
import Langlands.Cohomology.AcyclicResolution.Comparison
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # Cohomology of locally finite families on compact Hausdorff spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.CompactDirectSum

open Langlands.Sheaf Langlands.Sheaf.LocallyFiniteSum TopologicalDerivedSections

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (B : Type u)
  {G : TopCat.Sheaf (ModuleCat.{u} R) X}

/-- The degree-zero augmentation of an injective resolution. -/
def augZero (I : InjectiveResolution G) : G ⟶ I.cocomplex.X 0 :=
  ((CochainComplex.fromSingle₀Equiv I.cocomplex G) I.ι).1

theorem augZero_comp_d (I : InjectiveResolution G) : augZero I ≫ I.cocomplex.d 0 1 = 0 :=
  ((CochainComplex.fromSingle₀Equiv I.cocomplex G) I.ι).2

/-- Locally finite families of the terms of an injective resolution. -/
abbrev sumComplex (I : InjectiveResolution G) :
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ :=
  ((LocallyFiniteSum.functor B).mapHomologicalComplex _).obj I.cocomplex

/-- Its degree-zero augmentation. -/
def sumAug (I : InjectiveResolution G) :
    (LocallyFiniteSum.functor B).obj G ⟶ (sumComplex B I).X 0 :=
  LocallyFiniteSum.map B (augZero I)

theorem sumAug_comp_d (I : InjectiveResolution G) : sumAug B I ≫ (sumComplex B I).d 0 1 = 0 := by
  change (LocallyFiniteSum.functor B).map (augZero I) ≫
    (LocallyFiniteSum.functor B).map (I.cocomplex.d 0 1) = 0
  rw [← Functor.map_comp, augZero_comp_d, Functor.map_zero]

/-- The augmentation of the complex of locally finite families. -/
def sumι (I : InjectiveResolution G) :
    (CochainComplex.single₀ _).obj ((LocallyFiniteSum.functor B).obj G) ⟶ sumComplex B I :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨sumAug B I, sumAug_comp_d B I⟩

theorem sumι_f_zero (I : InjectiveResolution G) : (sumι B I).f 0 = sumAug B I :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

instance mono_map_of_mono {G' : TopCat.Sheaf (ModuleCat.{u} R) X} (φ : G ⟶ G') [Mono φ] :
    Mono (LocallyFiniteSum.map B φ) := by
  have hinj (U : (Opens X)ᵒᵖ) : Function.Injective (φ.hom.app U) := by
    have h₁ : @Mono (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) _ G G' φ :=
      ‹Mono φ›
    have h₂ : Mono ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map φ) :=
      (sheafToPresheaf _ _).map_mono φ
    have : Mono (((sheafToPresheaf (Opens.grothendieckTopology X)
        (ModuleCat.{u} R)).map φ).app U) := inferInstance
    exact (ModuleCat.mono_iff_injective _).1 this
  have : ∀ U, Mono ((LocallyFiniteSum.map B φ).hom.app U) := fun U =>
    (ModuleCat.mono_iff_injective _).2 fun s t h => Subtype.ext (funext fun b =>
      hinj U (congrArg (fun r : submodule B G' U.unop => r.1 b) h))
  have : ∀ U, Mono (((sheafToPresheaf _ (ModuleCat.{u} R)).map
      (LocallyFiniteSum.map B φ)).app U) := this
  have : Mono ((sheafToPresheaf _ (ModuleCat.{u} R)).map (LocallyFiniteSum.map B φ)) :=
    NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ (ModuleCat.{u} R)).mono_of_mono_map this

instance quasiIso_sumι (I : InjectiveResolution G) : QuasiIso (sumι B I) :=
  ⟨fun n => by
    rcases n with _ | n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have hz : LocallyFiniteSum.map B (augZero I) ≫
            LocallyFiniteSum.map B (I.cocomplex.d 0 1) = 0 := by
          change (LocallyFiniteSum.functor B).map _ ≫ (LocallyFiniteSum.functor B).map _ = 0
          rw [← Functor.map_comp, augZero_comp_d, Functor.map_zero]
        have hmono : Mono (augZero I) := show Mono (I.ι.f 0) from inferInstance
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨exact_map (ShortComplex.mk _ _ (augZero_comp_d I)) I.exact₀ hz,
            mono_map_of_mono B (augZero I)⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · change 𝟙 ((LocallyFiniteSum.functor B).obj G) ≫ sumAug B I =
            (((CochainComplex.fromSingle₀Equiv (sumComplex B I)
              ((LocallyFiniteSum.functor B).obj G)).symm
              ⟨sumAug B I, sumAug_comp_d B I⟩).f 0 :
                (LocallyFiniteSum.functor B).obj G ⟶ _) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
          exact (sumι_f_zero B I).symm
        · change 𝟙 _ ≫ (sumComplex B I).d 0 1 = (sumComplex B I).d 0 1 ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
      all_goals first
        | rfl
        | exact (sumComplex B I).shape 0 0 (fun h : 0 + 1 = 0 => Nat.succ_ne_zero 0 h)
    · rw [quasiIsoAt_iff_exactAt]
      · have hz : LocallyFiniteSum.map B (I.cocomplex.d n (n + 1)) ≫
            LocallyFiniteSum.map B (I.cocomplex.d (n + 1) (n + 2)) = 0 := by
          change (LocallyFiniteSum.functor B).map _ ≫ (LocallyFiniteSum.functor B).map _ = 0
          rw [← Functor.map_comp, I.cocomplex.d_comp_d, Functor.map_zero]
        exact (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
          (by simp only [CochainComplex.next]; rfl)).2
            (exact_map (ShortComplex.mk _ _ (I.cocomplex.d_comp_d n (n + 1) (n + 2)))
              (I.exact_succ n) hz)
      · apply CochainComplex.exactAt_succ_single_obj⟩

section Single

open scoped Classical

variable {B}

/-- The family with a single nonzero member `b`. -/
def singleLinear (G : TopCat.Sheaf (ModuleCat.{u} R) X) (b : B) (U : Opens X) :
    G.obj.obj (op U) →ₗ[R] submodule B G U where
  toFun a := ⟨Pi.single b a, fun _ hx => ⟨U, le_rfl, hx, {b}, fun c hc => by
    rw [Finset.mem_singleton] at hc
    rw [Pi.single_eq_of_ne hc, map_zero]⟩⟩
  map_add' _ _ := Subtype.ext (Pi.single_add b _ _)
  map_smul' _ _ := Subtype.ext (Pi.single_smul' b _ _)

/-- The inclusion of a sheaf as the families supported at `b`, natural in the sheaf. -/
def singleNat (b : B) : 𝟭 (TopCat.Sheaf (ModuleCat.{u} R) X) ⟶ LocallyFiniteSum.functor B where
  app G := ObjectProperty.homMk
    { app U := ModuleCat.ofHom (singleLinear G b U.unop)
      naturality U V i := by
        ext a
        apply Subtype.ext
        funext c
        change (Pi.single b (G.obj.map i a) : B → G.obj.obj V) c =
          res G i.unop.le ((Pi.single b a : B → G.obj.obj U) c)
        by_cases hc : c = b
        · subst hc
          simp only [Pi.single_eq_same]
          rfl
        · simp only [Pi.single_eq_of_ne hc, map_zero] }
  naturality G G' φ := by
    apply ObjectProperty.hom_ext
    ext U a
    apply Subtype.ext
    funext c
    change (Pi.single b (φ.hom.app U a) : B → G'.obj.obj U) c =
      φ.hom.app U ((Pi.single b a : B → G.obj.obj U) c)
    by_cases hc : c = b
    · subst hc
      simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne hc, map_zero]

/-- The chain map from an injective resolution to the families supported at `b`. -/
def singleChain (I : InjectiveResolution G) (b : B) : I.cocomplex ⟶ sumComplex B I where
  f n := (singleNat b).app (I.cocomplex.X n)
  comm' i j _ := ((singleNat b).naturality (I.cocomplex.d i j)).symm

theorem ι_singleChain (I : InjectiveResolution G) (b : B) :
    I.ι ≫ singleChain I b = (CochainComplex.single₀ _).map ((singleNat b).app G) ≫ sumι B I := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    sumι_f_zero]
  exact (singleNat b).naturality (augZero I)

end Single

section Compact

open Langlands.Sheaf.CompactSoft Langlands.Algebra

variable [CompactSpace X] [T2Space X]

/-- Global sections. -/
abbrev Γ (X : TopCat.{u}) (R : Type u) [CommRing R] :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ ModuleCat.{u} R :=
  Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)

/-- On a compact Hausdorff space the complex of locally finite families of an injective
resolution has acyclic terms. -/
theorem isZero_sumComplex (I : InjectiveResolution G) (i n : ℕ) :
    IsZero (((Γ X R).rightDerived (n + 1)).obj ((sumComplex B I).X i)) := by
  have : IsCSoft (I.cocomplex.X i) := Langlands.Cohomology.CompactSoft.isCSoft_of_injective _
  exact isZero_ordinaryCohomology_of_isCSoft _ (isCSoft_sheaf this) n

theorem isIso_resolutionComparison_sum (I : InjectiveResolution G) (n : ℕ) :
    IsIso (AcyclicResolution.resolutionComparison (Γ X R) (sumι B I) n) :=
  (acyclicResolutionComparisonStatement _ _ (Γ X R) _ _ (sumι B I) inferInstance
    (isZero_sumComplex B I) (injectiveResolution _)
    (AcyclicResolution.lift (sumι B I) (𝟙 _) (injectiveResolution _).ι)
    (AcyclicResolution.comp_lift_id _ _)).2 n

omit [CompactSpace X] [T2Space X] in
theorem isIso_resolutionComparison_inj (I : InjectiveResolution G) (n : ℕ) :
    IsIso (AcyclicResolution.resolutionComparison (Γ X R) I.ι n) :=
  (acyclicResolutionComparisonStatement _ _ (Γ X R) _ _ I.ι inferInstance
    (fun i k => (Γ X R).isZero_rightDerived_obj_injective_succ k (I.cocomplex.X i))
    (injectiveResolution _) (AcyclicResolution.lift I.ι (𝟙 _) (injectiveResolution _).ι)
    (AcyclicResolution.comp_lift_id _ _)).2 n

open scoped Classical in
/-- On a compact space, global sections of the complex of locally finite families are the
finitely supported families of global sections. -/
def globalComplexIso (I : InjectiveResolution G) :
    ((Γ X R).mapHomologicalComplex _).obj (sumComplex B I) ≅
      ((FinsuppHomology.functor R B).mapHomologicalComplex _).obj
        (((Γ X R).mapHomologicalComplex _).obj I.cocomplex) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (globalEquiv (G := I.cocomplex.X i) (B := B)).toModuleIso) (by
      intro i j _
      ext s
      apply Finsupp.ext
      intro b
      rfl)

omit [T2Space X] in
open scoped Classical in
theorem singleChain_globalComplexIso (I : InjectiveResolution G) (b : B) :
    ((Γ X R).mapHomologicalComplex _).map (singleChain I b) ≫ (globalComplexIso B I).hom =
      FinsuppHomology.singleChain (((Γ X R).mapHomologicalComplex _).obj I.cocomplex) b := by
  ext i a
  apply Finsupp.ext
  intro c
  let a' : (I.cocomplex.X i).obj.obj (op ⊤) := a
  change (Pi.single b a' : B → (I.cocomplex.X i).obj.obj (op ⊤)) c =
    (Finsupp.single b a' : B →₀ (I.cocomplex.X i).obj.obj (op ⊤)) c
  rw [Pi.single_apply, Finsupp.single_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl

omit [CompactSpace X] [T2Space X] in
theorem lsum_comp_comp {M' M N N' : Type u} [AddCommGroup M'] [Module R M'] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (g : M' →ₗ[R] M) (K : B → M →ₗ[R] N) (f : N →ₗ[R] N') :
    Finsupp.lsum ℕ (fun b => f ∘ₗ K b ∘ₗ g) =
      f ∘ₗ Finsupp.lsum ℕ K ∘ₗ Finsupp.mapRange.linearMap g := by
  apply Finsupp.lhom_ext
  intro b x
  simp

omit [CompactSpace X] [T2Space X] in
theorem bijective_lsum_comp {M' M N N' : Type u} [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (g : M' →ₗ[R] M) (K : B → M →ₗ[R] N) (f : N →ₗ[R] N')
    (hg : Function.Bijective g) (hK : Function.Bijective (Finsupp.lsum ℕ K))
    (hf : Function.Bijective f) :
    Function.Bijective (Finsupp.lsum ℕ (fun b => f ∘ₗ K b ∘ₗ g)) := by
  rw [lsum_comp_comp]
  exact hf.comp (hK.comp (Finsupp.mapRange.linearEquiv (LinearEquiv.ofBijective g hg)).bijective)

/-- **Cohomology commutes with locally finite families on compact Hausdorff spaces.** The
inclusions of the members induce a bijection from finitely supported families of cohomology
classes of `G` to the cohomology of the sheaf of locally finite families of sections of `G`. -/
theorem lsum_cohomology_bijective (G : TopCat.Sheaf (ModuleCat.{u} R) X) (n : ℕ) :
    Function.Bijective (Finsupp.lsum ℕ (fun b : B =>
      ((ordinaryCohomology X R n).map ((singleNat b).app G)).hom)) := by
  let I := injectiveResolution G
  let rI := AcyclicResolution.resolutionComparison (Γ X R) I.ι n
  let rS := AcyclicResolution.resolutionComparison (Γ X R) (sumι B I) n
  have : IsIso rI := isIso_resolutionComparison_inj I n
  have : IsIso rS := isIso_resolutionComparison_sum B I n
  let C := ((Γ X R).mapHomologicalComplex _).obj I.cocomplex
  let E := globalComplexIso B I
  have hsc (b : B) : ((Γ X R).mapHomologicalComplex _).map (singleChain I b) =
      FinsuppHomology.singleChain C b ≫ E.inv :=
    (Iso.eq_comp_inv E).mpr (singleChain_globalComplexIso B I b)
  have hmap (b : B) : ((Γ X R).rightDerived n).map ((singleNat b).app G) =
      inv rI ≫ (HomologicalComplex.homologyMap (FinsuppHomology.singleChain C b) n ≫
        HomologicalComplex.homologyMap E.inv n) ≫ rS := by
    have h := AcyclicResolution.resolutionComparison_naturality (Γ X R) I.ι (sumι B I)
      ((singleNat b).app G) (singleChain I b) (ι_singleChain I b) n
    rw [← IsIso.inv_comp_eq] at h
    rw [← h]
    change inv rI ≫ HomologicalComplex.homologyMap
      (((Γ X R).mapHomologicalComplex _).map (singleChain I b)) n ≫ rS = _
    rw [hsc b, HomologicalComplex.homologyMap_comp]
    rfl
  have hfun : (fun b : B => ((ordinaryCohomology X R n).map ((singleNat b).app G)).hom) =
      fun b => (rS.hom ∘ₗ (HomologicalComplex.homologyMap E.inv n).hom) ∘ₗ
        (HomologicalComplex.homologyMap (FinsuppHomology.singleChain C b) n).hom ∘ₗ
          (inv rI).hom := by
    funext b
    change (((Γ X R).rightDerived n).map ((singleNat b).app G)).hom = _
    rw [hmap b]
    rfl
  rw [hfun]
  have h₁ : Function.Bijective (rS.hom ∘ₗ (HomologicalComplex.homologyMap E.inv n).hom) :=
    (ConcreteCategory.bijective_of_isIso rS).comp (ConcreteCategory.bijective_of_isIso _)
  exact bijective_lsum_comp (B := B) (inv rI).hom _ _
    (ConcreteCategory.bijective_of_isIso (inv rI))
    (FinsuppHomology.lsum_homologyMap_bijective (B := B) C n) h₁

end Compact

end Langlands.Cohomology.CompactDirectSum
