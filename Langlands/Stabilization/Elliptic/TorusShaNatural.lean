import Langlands.Stabilization.Elliptic.TorusShaImage

/-! # Naturality of the finite-level image computation in the lattice -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaNatural

open _root_.CategoryTheory NumberField IsDedekindDomain
open Langlands.ClassFieldTheory.Global Langlands.Tate IdeleTensorSupport TorusShaImage
open scoped _root_.CategoryTheory.MonoidalCategory

set_option autoImplicit false

section Generic

/-- The map of quotients induced by a linear map, as an additive map. -/
def quotMap {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M →ₗ[S] N) (P : Submodule S M) (Q : Submodule S N) (h : P ≤ Q.comap f) :
    (M ⧸ P) →+ (N ⧸ Q) :=
  (Submodule.mapQ P Q f h).toAddMonoidHom

theorem quotMap_mk {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] (f : M →ₗ[S] N) (P : Submodule S M) (Q : Submodule S N) (h : P ≤ Q.comap f)
    (x : M) : quotMap f P Q h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  rfl

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The map induced by a morphism on degree `-2` Tate cohomology modulo corestrictions. -/
def tateMap {X Y : Rep.{u} R G} (φ : X ⟶ Y) {ι : Type*} (D : ι → Subgroup G)
    [∀ i, Fintype (D i)] [∀ i, Fintype (G ⧸ D i)] :
    (tateCohomology X (-2) ⧸ ⨆ i, LinearMap.range (corestriction (D i) X (-2))) →+
      (tateCohomology Y (-2) ⧸ ⨆ i, LinearMap.range (corestriction (D i) Y (-2))) :=
  quotMap ((tateCohomologyFunctor (-2)).map φ).hom _ _ (by
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    refine Submodule.mem_iSup_of_mem i ⟨(tateCohomologyFunctor (-2)).map
      ((Rep.resFunctor (D i).subtype).map φ) z, ?_⟩
    exact (corestriction_naturality (D i) (-2) φ z).symm)

/-- The map induced by a morphism on first homology modulo corestrictions. -/
def homologyMap {X Y : Rep.{u} R G} (φ : X ⟶ Y) {ι : Type*} (D : ι → Subgroup G) :
    (groupHomology X 1 ⧸ ⨆ i, LinearMap.range
        (groupHomology.map (D i).subtype (𝟙 (Rep.res (D i).subtype X)) 1).hom) →+
      (groupHomology Y 1 ⧸ ⨆ i, LinearMap.range
        (groupHomology.map (D i).subtype (𝟙 (Rep.res (D i).subtype Y)) 1).hom) :=
  quotMap (groupHomology.map (MonoidHom.id G) φ 1).hom _ _ (by
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    refine Submodule.mem_iSup_of_mem i ⟨groupHomology.map (MonoidHom.id (D i))
      ((Rep.resFunctor (D i).subtype).map φ) 1 z, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← groupHomology.map_comp,
      ← groupHomology.map_comp]
    rfl)

theorem homologyQuotientEquiv_natural {X Y : Rep.{u} R G} (φ : X ⟶ Y) {ι : Type*}
    (D : ι → Subgroup G) [∀ i, Fintype (D i)] [∀ i, Fintype (G ⧸ D i)]
    (z : tateCohomology X (-2) ⧸ ⨆ i, LinearMap.range (corestriction (D i) X (-2))) :
    homologyQuotientEquiv Y D (tateMap φ D z) = homologyMap φ D (homologyQuotientEquiv X D z) := by
  induction z using Submodule.Quotient.induction_on with
  | H w =>
    change Submodule.Quotient.mk (((TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).app
        Y).hom ((tateCohomologyFunctor (-2)).map φ w)) =
      Submodule.Quotient.mk (groupHomology.map (MonoidHom.id G) φ 1
        (((TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).app X).hom w))
    congr 1
    exact ConcreteCategory.congr_hom
      ((TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).hom.naturality φ) w

end Generic

section Theta

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E]

local notation "J" => relativeIdeleRepresentation F E
local notation "C" => relativeIdeleClassRepresentation F E
local notation "q" => ideleQuotientCoefficients F E

variable {X Y : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E)} (φ : X ⟶ Y)

omit [NumberField F] [IsGalois F E] in
theorem quot_tensor_comm :
    (q ⊗ₘ 𝟙 X) ≫ (𝟙 C ⊗ₘ φ) = (𝟙 J ⊗ₘ φ) ≫ (q ⊗ₘ 𝟙 Y) := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

/-- The map induced by `φ` on degree-`m` Tate cohomology of `C ⊗ -` modulo the image of
`J ⊗ -`. -/
def zeroMap (m : ℤ) :
    (tateCohomology (C ⊗ X) m ⧸
        LinearMap.range ((tateCohomologyFunctor m).map (q ⊗ₘ 𝟙 X)).hom) →+
      (tateCohomology (C ⊗ Y) m ⧸
        LinearMap.range ((tateCohomologyFunctor m).map (q ⊗ₘ 𝟙 Y)).hom) :=
  quotMap ((tateCohomologyFunctor m).map (𝟙 C ⊗ₘ φ)).hom _ _ (by
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    refine ⟨(tateCohomologyFunctor m).map (𝟙 J ⊗ₘ φ) z, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, quot_tensor_comm])

/-- The map induced by `φ` on invariants of `C ⊗ -` modulo the image of those of `J ⊗ -`. -/
def cokMap :
    ((C ⊗ X : Rep _ _).ρ.invariants ⧸
        LinearMap.range ((Rep.invariantsFunctor _ _).map (q ⊗ₘ 𝟙 X)).hom) →+
      ((C ⊗ Y : Rep _ _).ρ.invariants ⧸
        LinearMap.range ((Rep.invariantsFunctor _ _).map (q ⊗ₘ 𝟙 Y)).hom) :=
  quotMap ((Rep.invariantsFunctor _ _).map (𝟙 C ⊗ₘ φ)).hom _ _ (by
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    refine ⟨(Rep.invariantsFunctor _ _).map (𝟙 J ⊗ₘ φ) z, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, quot_tensor_comm])

omit [IsGalois F E] in
theorem zeroCokernelAddEquiv_natural (hX : Function.Surjective (q ⊗ₘ 𝟙 X).hom)
    (hY : Function.Surjective (q ⊗ₘ 𝟙 Y).hom)
    (x : (C ⊗ X : Rep _ _).ρ.invariants ⧸
        LinearMap.range ((Rep.invariantsFunctor _ _).map (q ⊗ₘ 𝟙 X)).hom) :
    zeroCokernelAddEquiv _ hY (cokMap φ x) = zeroMap φ 0 (zeroCokernelAddEquiv _ hX x) := by
  induction x using Submodule.Quotient.induction_on with
  | H b =>
    change Submodule.Quotient.mk (zeroClass (C ⊗ Y) ((Rep.invariantsFunctor _ _).map
      (𝟙 C ⊗ₘ φ) b)) = Submodule.Quotient.mk ((tateCohomologyFunctor 0).map (𝟙 C ⊗ₘ φ)
        (zeroClass (C ⊗ X) b))
    rw [zeroClass_naturality]

section Blocks

variable (wf : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
  [hwf : ∀ v, (wf v).asIdeal.LiesOver v.asIdeal] (wi : InfinitePlace F → InfinitePlace E)
  (hwi : ∀ v, (wi v).comap (algebraMap F E) = v)
  [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
  [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
  [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} Y]
  [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} Y]
  [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
  [∀ i, Fintype (blockSubgroup wf wi i)]
  (hinf : ∀ v, ∃ w : groupCohomology (Rep.res (blockSubgroup wf wi (.inr v)).subtype
        (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup wf wi (.inr v)))
          ((Rep.resFunctor (blockSubgroup wf wi (.inr v)).subtype).map
            (ideleQuotientCoefficients F E)) 2).hom w =
        (groupCohomology.map (blockSubgroup wf wi (.inr v)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F E))

theorem thetaQuotientEquiv_natural
    (z : tateCohomology X (-2) ⧸
      ⨆ i, LinearMap.range (corestriction (blockSubgroup wf wi i) X (-2))) :
    thetaQuotientEquiv wf wi hwi Y hinf (tateMap φ (blockSubgroup wf wi) z) =
      zeroMap φ (2 + -2) (thetaQuotientEquiv wf wi hwi X hinf z) := by
  induction z using Submodule.Quotient.induction_on with
  | H w =>
    rw [tateMap, quotMap_mk, thetaQuotientEquiv_mk (wf := wf) (wi := wi) (hwi := hwi) (X := Y) (hinf := hinf),
      thetaQuotientEquiv_mk (wf := wf) (wi := wi) (hwi := hwi) (X := X) (hinf := hinf), zeroMap, quotMap_mk]
    congr 1
    unfold tensorH2Cup
    rw [tensorCup_naturality, CategoryTheory.Functor.map_id]
    rfl

include hwi in
theorem cokernelEquiv_symm_natural (r : groupHomology X 1 ⧸ ⨆ i, LinearMap.range
      (groupHomology.map (blockSubgroup wf wi i).subtype
        (𝟙 (Rep.res (blockSubgroup wf wi i).subtype X)) 1).hom) :
    cokMap φ ((cokernelEquiv wf wi hwi X hinf).symm r) =
      (cokernelEquiv wf wi hwi Y hinf).symm (homologyMap φ (blockSubgroup wf wi) r) := by
  apply (zeroCokernelAddEquiv _ (quot_tensor_surjective Y)).injective
  rw [zeroCokernelAddEquiv_natural φ (quot_tensor_surjective X) (quot_tensor_surjective Y)]
  have hX := cokernelEquiv_symm_apply (wf := wf) (wi := wi) (hwi := hwi) (X := X) (hinf := hinf) r
  have hY := cokernelEquiv_symm_apply (wf := wf) (wi := wi) (hwi := hwi) (X := Y) (hinf := hinf)
    (homologyMap φ (blockSubgroup wf wi) r)
  have hhom : (homologyQuotientEquiv Y (blockSubgroup wf wi)).symm
      (homologyMap φ (blockSubgroup wf wi) r) =
        tateMap φ (blockSubgroup wf wi) ((homologyQuotientEquiv X (blockSubgroup wf wi)).symm r) := by
    rw [AddEquiv.symm_apply_eq, homologyQuotientEquiv_natural, AddEquiv.apply_symm_apply]
  rw [hX, hY, hhom, thetaQuotientEquiv_natural]
  rfl

include hwi in
/-- **Naturality of the finite-level image computation** in the lattice. -/
theorem cokernelEquiv_natural
    (x : (C ⊗ X : Rep _ _).ρ.invariants ⧸
        LinearMap.range ((Rep.invariantsFunctor _ _).map (q ⊗ₘ 𝟙 X)).hom) :
    cokernelEquiv wf wi hwi Y hinf (cokMap φ x) =
      homologyMap φ (blockSubgroup wf wi) (cokernelEquiv wf wi hwi X hinf x) := by
  obtain ⟨r, rfl⟩ := (cokernelEquiv wf wi hwi X hinf).symm.surjective x
  rw [cokernelEquiv_symm_natural, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Blocks

end Theta

end Langlands.Stabilization.Elliptic.TorusShaNatural
