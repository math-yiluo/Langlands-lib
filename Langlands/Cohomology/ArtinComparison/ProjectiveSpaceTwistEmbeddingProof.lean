import Langlands.AlgebraicGeometry.Picard.CocycleLineBundleGauge
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistEmbedding
import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize
import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized
import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Invertible
import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Strict
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCharts
import StacksFrontier.AlgebraicGeometry.AssociatedPointsMono.Basic
import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic

/-! # Embedding a module on projective space into copies of a twist: the proof

This module proves `Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistEmbeddingStatement`
as `Langlands.Cohomology.ArtinComparison.projectiveSpaceTwistEmbedding`.

Write `X = ℙⁿ_S`, `𝒪(1)` for `projectiveSpaceTwistingSheaf n S`, `xᵢ ∈ Γ(X, 𝒪(1))` for the
pulled-back homogeneous coordinates and `D₊(xᵢ)` for the standard opens. Multiplication by
`xᵢ` is a map `𝒪_X ⟶ 𝒪(1)` that becomes an isomorphism after restriction to `D₊(xᵢ)`, since
`xᵢ` generates `𝒪(1)` there. Tensor powers of it give `𝒪_X ⟶ 𝒪(k)`, and tensoring with `F`
gives `F ⟶ F(k)`, `f ↦ f ⊗ xᵢᵏ`; both restrict to isomorphisms on `D₊(xᵢ)`, because restriction
along an open immersion commutes with tensor products. The map `F ⟶ F(k)ⁿ⁺¹` with these
components is a monomorphism: a section killed by it vanishes on every `U ∩ D₊(xᵢ)`, and the
`D₊(xᵢ)` cover `X`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.RelativeSerreVanishing Stacks.AmpleProjectiveImmersion
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso
  tensorPowModuleAddIso)
open Stacks.RelativeVeryAmple (tensorPowModuleCongr)
open Stacks.TensorSheafSpellingIso (tensorModulesRightUnitor)

namespace Langlands.Cohomology.ArtinComparison

namespace ProjectiveSpaceTwistEmbeddingProof

/-- The tensor product of `𝒪_X`-modules, as a bifunctor, in the spelling of the ring sheaf used
by the tensor powers `Stacks.Ample.tensorPowModule`. -/
abbrev tensorFunctor (X : Scheme.{u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩

section Restriction

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- Restriction along an open immersion commutes with the tensor product, naturally in both
factors. -/
def restrictTensorNatIso :
    Functor.uncurry.obj (tensorFunctor Y) ⋙ Scheme.Modules.restrictFunctor j ≅
    Functor.prod (Scheme.Modules.restrictFunctor j) (Scheme.Modules.restrictFunctor j) ⋙
      Functor.uncurry.obj (tensorFunctor X) :=
  Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback j) ≪≫
    Stacks.PullbackTensorIso.pullbackTensorIso j.toLRSHom.toShHom ≪≫
    Functor.isoWhiskerRight (NatIso.prod (Scheme.Modules.restrictFunctorIsoPullback j).symm
      (Scheme.Modules.restrictFunctorIsoPullback j).symm) _

/-- A morphism of `𝒪_Y`-modules whose restriction along `j` is an isomorphism. -/
def RestrictIso {A B : Y.Modules} (f : A ⟶ B) : Prop :=
  IsIso ((Scheme.Modules.restrictFunctor j).map f)

theorem RestrictIso.of_isIso {A B : Y.Modules} (f : A ⟶ B) [IsIso f] : RestrictIso j f := by
  unfold RestrictIso; infer_instance

theorem RestrictIso.comp {A B C : Y.Modules} {f : A ⟶ B} {g : B ⟶ C}
    (hf : RestrictIso j f) (hg : RestrictIso j g) : RestrictIso j (f ≫ g) := by
  unfold RestrictIso at *
  rw [Functor.map_comp]
  infer_instance

theorem RestrictIso.of_iso_hom {A B : Y.Modules} (e : A ≅ B) : RestrictIso j e.hom := by
  unfold RestrictIso; infer_instance

theorem RestrictIso.of_iso_inv {A B : Y.Modules} (e : A ≅ B) : RestrictIso j e.inv := by
  unfold RestrictIso; infer_instance

theorem RestrictIso.cancel_left {A B C : Y.Modules} {f : A ⟶ B} (hf : IsIso f) {g : B ⟶ C}
    (h : RestrictIso j (f ≫ g)) : RestrictIso j g := by
  unfold RestrictIso at *
  rw [Functor.map_comp] at h
  exact IsIso.of_isIso_comp_left ((Scheme.Modules.restrictFunctor j).map f) _

theorem RestrictIso.cancel_right {A B C : Y.Modules} {f : A ⟶ B} {g : B ⟶ C} (hg : IsIso g)
    (h : RestrictIso j (f ≫ g)) : RestrictIso j f := by
  unfold RestrictIso at *
  rw [Functor.map_comp] at h
  exact IsIso.of_isIso_comp_right _ ((Scheme.Modules.restrictFunctor j).map g)

theorem restrictIso_uncurry_map {p q : Y.Modules × Y.Modules} (f : p ⟶ q)
    (h₁ : RestrictIso j f.1) (h₂ : RestrictIso j f.2) :
    RestrictIso j ((Functor.uncurry.obj (tensorFunctor Y)).map f) := by
  have : IsIso ((Functor.prod (Scheme.Modules.restrictFunctor j)
      (Scheme.Modules.restrictFunctor j)).map f) := by
    rw [isIso_prod_iff]; exact ⟨h₁, h₂⟩
  have : IsIso ((Functor.prod (Scheme.Modules.restrictFunctor j)
      (Scheme.Modules.restrictFunctor j) ⋙ Functor.uncurry.obj (tensorFunctor X)).map f) := by
    rw [Functor.comp_map]; infer_instance
  exact (NatIso.isIso_map_iff (restrictTensorNatIso j) f).mpr this

theorem restrictIso_tensorObj_map (A : Y.Modules) {B B' : Y.Modules} (g : B ⟶ B')
    (hg : RestrictIso j g) : RestrictIso j (((tensorFunctor Y).obj A).map g) := by
  have h : RestrictIso j (((tensorFunctor Y).map (𝟙 A)).app B ≫
      ((tensorFunctor Y).obj A).map g) :=
    restrictIso_uncurry_map j (p := (A, B)) (q := (A, B')) (𝟙 A, g)
      (RestrictIso.of_isIso j _) hg
  exact RestrictIso.cancel_left j
    (Iso.isIso_hom (((tensorFunctor Y).mapIso (Iso.refl A)).app B)) h

theorem restrictIso_tensorMap_app {A A' : Y.Modules} (f : A ⟶ A') (B : Y.Modules)
    (hf : RestrictIso j f) : RestrictIso j (((tensorFunctor Y).map f).app B) := by
  have h : RestrictIso j (((tensorFunctor Y).map f).app B ≫
      ((tensorFunctor Y).obj A').map (𝟙 B)) :=
    restrictIso_uncurry_map j (p := (A, B)) (q := (A', B)) (f, 𝟙 B) hf
      (RestrictIso.of_isIso j _)
  exact RestrictIso.cancel_right j
    (Iso.isIso_hom (((tensorFunctor Y).obj A').mapIso (Iso.refl B))) h

end Restriction

section Coordinates

variable (S : Scheme.{u}) (n : ℕ)

/-- The `i`-th homogeneous coordinate, as a global section of `𝒪(1)` on `ℙⁿ_S`. -/
def coordSection (i : Fin (n + 1)) : Γ(projectiveSpaceTwistingSheaf n S, ⊤) :=
  Stacks.TwistPullbackPinned.pullbackCoordSection
    (projectiveSpaceOver.toIntegralAtUniverse n S) i

/-- Multiplication by the `i`-th homogeneous coordinate, `𝒪 ⟶ 𝒪(1)`. -/
def coordHom (i : Fin (n + 1)) :
    SheafOfModules.unit (projectiveSpaceOver n S).ringCatSheaf ⟶
      projectiveSpaceTwistingSheaf n S :=
  (SheafOfModules.unitHomEquiv (projectiveSpaceTwistingSheaf n S)).symm
    (Stacks.SheafOfModules.sectionsOfTopOfRingSheaf _ (coordSection S n i))

theorem coordHom_app_one (i : Fin (n + 1)) (W : (projectiveSpaceOver n S).Opens) :
    Scheme.Modules.Hom.app (coordHom S n i) W (1 : Γ(projectiveSpaceOver n S, W)) =
      (projectiveSpaceTwistingSheaf n S).presheaf.map (homOfLE le_top).op
        (coordSection S n i) := by
  have h := SheafOfModules.unitHomEquiv_apply_coe (projectiveSpaceTwistingSheaf n S)
    (coordHom S n i) (op W)
  have h2 : SheafOfModules.unitHomEquiv (projectiveSpaceTwistingSheaf n S) (coordHom S n i) =
      Stacks.SheafOfModules.sectionsOfTopOfRingSheaf _ (coordSection S n i) :=
    Equiv.apply_symm_apply _ _
  rw [h2] at h
  exact h.symm

theorem coordHom_app (i : Fin (n + 1)) (W : (projectiveSpaceOver n S).Opens)
    (a : Γ(projectiveSpaceOver n S, W)) :
    Scheme.Modules.Hom.app (coordHom S n i) W a =
      a • (projectiveSpaceTwistingSheaf n S).presheaf.map (homOfLE le_top).op
        (coordSection S n i) := by
  have h := Scheme.Modules.Hom.app_smul (coordHom S n i) a
    (1 : Γ(projectiveSpaceOver n S, W))
  rw [coordHom_app_one] at h
  refine Eq.trans ?_ h
  exact congrArg _ (mul_one a).symm

theorem standardOpen_le_nonvanishingOpen (i : Fin (n + 1)) :
    AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i ≤
      Stacks.NonvanishingOpen.nonvanishingOpen _ (projectiveSpaceTwistingSheaf n S)
        (coordSection S n i) := fun _ hy =>
  Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections _ _ _
    (Stacks.TwistPullbackPinned.mem_nonvanishingLocus_coordGlobalSection i hy)

theorem restrictIso_coordHom (i : Fin (n + 1)) :
    RestrictIso (AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i).ι
      (coordHom S n i) := by
  unfold RestrictIso
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  have hle := (Scheme.Opens.ι_image_le _ V).trans (standardOpen_le_nonvanishingOpen S n i)
  have hb := Stacks.NonvanishingSpelling.bijective_smul _ _ (coordSection S n i) hle
  have hf : (fun a : Γ(projectiveSpaceOver n S,
        (AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i).ι ''ᵁ V) =>
      a • (projectiveSpaceTwistingSheaf n S).presheaf.map (homOfLE le_top).op
        (coordSection S n i)) =
      ⇑(ConcreteCategory.hom (Scheme.Modules.Hom.app (coordHom S n i)
        ((AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i).ι ''ᵁ V))) :=
    funext fun a => (coordHom_app S n i _ a).symm
  rw [hf] at hb
  exact hb

/-- Multiplication by the `k`-th power of the `i`-th homogeneous coordinate, `𝒪 ⟶ 𝒪(k)`. -/
def coordPow (i : Fin (n + 1)) : (k : ℕ) →
    (SheafOfModules.unit (projectiveSpaceOver n S).ringCatSheaf ⟶
      tensorPowModule (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S) (k : ℤ))
  | 0 => (tensorPowModuleZeroIso _ _).inv
  | k + 1 =>
    (tensorModulesRightUnitor _ (SheafOfModules.unit _)).inv ≫
      ((tensorFunctor _).map (coordPow i k)).app _ ≫
      ((tensorFunctor _).obj _).map (coordHom S n i ≫ (tensorPowModuleOneIso _ _).inv) ≫
      (tensorPowModuleAddIso _ _ k 1).hom ≫ (tensorPowModuleCongr _ _ (by push_cast; rfl)).hom

theorem restrictIso_coordPow (i : Fin (n + 1)) (k : ℕ) :
    RestrictIso (AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i).ι
      (coordPow S n i k) := by
  induction k with
  | zero =>
    simp only [coordPow]
    exact RestrictIso.of_iso_inv _ (tensorPowModuleZeroIso _ _)
  | succ k ih =>
    simp only [coordPow]
    exact RestrictIso.comp _ (RestrictIso.of_iso_inv _ (tensorModulesRightUnitor _ _))
      (RestrictIso.comp _ (restrictIso_tensorMap_app _ _ _ ih)
        (RestrictIso.comp _ (restrictIso_tensorObj_map _ _ _
          (RestrictIso.comp _ (restrictIso_coordHom S n i)
            (RestrictIso.of_iso_inv _ (tensorPowModuleOneIso _ _))))
          (RestrictIso.comp _ (RestrictIso.of_iso_hom _ (tensorPowModuleAddIso _ _ _ _))
            (RestrictIso.of_iso_hom _ (tensorPowModuleCongr _ _ _)))))

variable {S n}

/-- The `i`-th component `f ↦ f ⊗ xᵢᵏ` of the embedding, `F ⟶ F(k)`. -/
def coordTwistHom (F : (projectiveSpaceOver n S).Modules) (k : ℕ) (i : Fin (n + 1)) :
    F ⟶ (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F :=
  (tensorModulesRightUnitor _ F).inv ≫ ((tensorFunctor _).obj F).map (coordPow S n i k)

theorem restrictIso_coordTwistHom (F : (projectiveSpaceOver n S).Modules) (k : ℕ)
    (i : Fin (n + 1)) :
    RestrictIso (AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i).ι
      (coordTwistHom F k i) :=
  RestrictIso.comp _ (RestrictIso.of_iso_inv _ (tensorModulesRightUnitor _ _))
    (restrictIso_tensorObj_map _ _ _ (restrictIso_coordPow S n i k))

end Coordinates

end ProjectiveSpaceTwistEmbeddingProof

open ProjectiveSpaceTwistEmbeddingProof

/-- The category of `𝒪_X`-modules is abelian, hence has finite biproducts. -/
local instance (X : Scheme.{u}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

/-- **A module on `ℙⁿ_S` embeds into `n + 1` copies of its `k`-th twist**, by the map whose
`i`-th component is `f ↦ f ⊗ xᵢᵏ`. -/
theorem projectiveSpaceTwistEmbedding : ProjectiveSpaceTwistEmbeddingStatement.{u} := by
  intro S n k F
  have : HasBiproduct (C := (projectiveSpaceOver n S).Modules)
      (fun _ : Fin (n + 1) => (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F) :=
    HasBiproductsOfShape.has_biproduct _
  refine ⟨n + 1, biproduct.bicone (C := (projectiveSpaceOver n S).Modules)
      (fun _ : Fin (n + 1) => (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F),
    biproduct.isBilimit _, biproduct.lift (C := (projectiveSpaceOver n S).Modules)
      (fun i => coordTwistHom F k i), ?_⟩
  apply Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_app_injective
  intro U s₁ s₂ hs
  have hcov : U ≤ ⨆ i, U ⊓ AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i := by
    rw [← inf_iSup_eq, AlgebraicGeometry.StacksProjectiveSpace.iSup_standardOpen_eq_top,
      inf_top_eq]
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩
    (fun i => U ⊓ AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i) U
    (fun i => homOfLE inf_le_left) hcov s₁ s₂ fun i => ?_
  apply (Stacks.AlgebraicGeometry.ProjTwistMono.bijective_app_of_isIso_restrict
    (coordTwistHom F k i) (restrictIso_coordTwistHom F k i) inf_le_right).1
  have key : ∀ s : Γ(F, U),
      Scheme.Modules.Hom.app (coordTwistHom F k i)
          (U ⊓ AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i)
          (F.presheaf.map (homOfLE inf_le_left).op s) =
        Scheme.Modules.Hom.app (biproduct.π (C := (projectiveSpaceOver n S).Modules)
            (fun _ : Fin (n + 1) => (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F) i)
          (U ⊓ AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i)
          ((biproduct (C := (projectiveSpaceOver n S).Modules)
              (fun _ : Fin (n + 1) =>
                (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F)).presheaf.map
            (homOfLE inf_le_left).op
            (Scheme.Modules.Hom.app (biproduct.lift (C := (projectiveSpaceOver n S).Modules)
              (fun i => coordTwistHom F k i)) U s)) := by
    intro s
    have h₁ := biproduct.lift_π (C := (projectiveSpaceOver n S).Modules)
      (fun i => coordTwistHom F k i) i
    refine (congrArg (fun φ => Scheme.Modules.Hom.app φ
        (U ⊓ AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i)
        (F.presheaf.map (homOfLE inf_le_left).op s)) h₁).symm.trans ?_
    exact congrArg (Scheme.Modules.Hom.app (biproduct.π (C := (projectiveSpaceOver n S).Modules)
        (fun _ : Fin (n + 1) => (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F) i)
        (U ⊓ AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i))
      (Langlands.AlgebraicGeometry.Picard.CocycleGluing.app_presheaf_map _ inf_le_left s)
  refine (key s₁).trans ?_
  rw [hs]
  exact (key s₂).symm

end Langlands.Cohomology.ArtinComparison
