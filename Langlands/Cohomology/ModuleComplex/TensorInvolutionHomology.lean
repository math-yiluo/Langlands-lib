import Langlands.Cohomology.ModuleComplex.CochainInvolutionHomology
import Langlands.Cohomology.ModuleComplex.LowDegreeTensorKunneth

/-! # Cohomology of the tensor of two cochain eigensummands -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HomologicalComplex Langlands.Algebra
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.ModuleComplex

variable {R : Type u} [CommRing R]
local notation "up" => ComplexShape.up ℕ
private abbrev moduleTensor (R : Type u) [CommRing R] := curriedTensor (ModuleCat.{u} R)
local notation "F" => moduleTensor R

section TensorMaps

variable {A B C D : CochainComplex (ModuleCat.{u} R) ℕ}

/-- The tensor of cochain maps sends the included tensor to the included
tensor of the images. -/
lemma tensorCochainMap_apply_ι_tmul (f : A ⟶ C) (g : B ⟶ D)
    (p q n : ℕ) (h : p + q = n) (x : A.X p) (y : B.X q) :
    (mapBifunctorMap f g F up).f n (ιMapBifunctor A B F up p q n h (x ⊗ₜ[R] y)) =
      ιMapBifunctor C D F up p q n h (f.f p x ⊗ₜ[R] g.f q y) := by
  have he := ConcreteCategory.congr_hom (ι_mapBifunctorMap f g F up p q n h) (x ⊗ₜ[R] y)
  exact he

/-- The tensor of degree-one cycles is natural for tensors of cochain maps. -/
lemma tensorDegreeOneCycles_cyclesMap (f : A ⟶ C) (g : B ⟶ D) (x : A.cycles 1) (y : B.cycles 1) :
    cyclesMap (mapBifunctorMap f g F up) 2 (tensorDegreeOneCycles A B (x ⊗ₜ[R] y)) =
      tensorDegreeOneCycles C D (cyclesMap f 1 x ⊗ₜ[R] cyclesMap g 1 y) := by
  apply (ModuleCat.mono_iff_injective ((tensorCochain C D).iCycles 2)).1 inferInstance
  have ic : ∀ {K L : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) (i : ℕ) (z : K.cycles i),
      L.iCycles i (cyclesMap φ i z) = φ.f i (K.iCycles i z) := fun φ i z =>
    ConcreteCategory.congr_hom (cyclesMap_i φ i) z
  have h₁ := ConcreteCategory.congr_hom (tensorDegreeOneCycles_i A B) (x ⊗ₜ[R] y)
  have h₂ := ConcreteCategory.congr_hom (tensorDegreeOneCycles_i C D)
    (cyclesMap f 1 x ⊗ₜ[R] cyclesMap g 1 y)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h₁ h₂
  rw [ic, h₁, h₂, ic, ic]
  exact tensorCochainMap_apply_ι_tmul f g 1 1 2 rfl _ _

private lemma tensorCochain_hom_ext {K : CochainComplex (ModuleCat.{u} R) ℕ}
    {f g : tensorCochain A B ⟶ K}
    (h : ∀ p q n (hn : p + q = n) (x : A.X p) (y : B.X q),
      f.f n (ιMapBifunctor A B F up p q n hn (x ⊗ₜ[R] y)) =
        g.f n (ιMapBifunctor A B F up p q n hn (x ⊗ₜ[R] y))) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply mapBifunctor.hom_ext
  intro p q hpq
  apply ModuleCat.hom_ext
  exact TensorProduct.ext' (h p q n hpq)

end TensorMaps

variable (A B : CochainComplex (ModuleCat.{u} R) ℕ)

/-- Apply an endomorphism in the first factor of a total tensor complex. -/
def tensorFirstEnd : (A ⟶ A) →ₗ[R] (tensorCochain A B ⟶ tensorCochain A B) where
  toFun a := mapBifunctorMap a (𝟙 B) F up
  map_add' f g := by
    apply tensorCochain_hom_ext
    intro p q n hn x y
    simp only [HomologicalComplex.add_f_apply, ModuleCat.hom_add, LinearMap.add_apply,
      tensorCochainMap_apply_ι_tmul, TensorProduct.add_tmul, map_add]
  map_smul' r f := by
    apply tensorCochain_hom_ext
    intro p q n hn x y
    simp only [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
      tensorCochainMap_apply_ι_tmul, ← TensorProduct.smul_tmul', map_smul]
    rfl

/-- Apply an endomorphism in the second factor of a total tensor complex. -/
def tensorSecondEnd : (B ⟶ B) →ₗ[R] (tensorCochain A B ⟶ tensorCochain A B) where
  toFun b := mapBifunctorMap (𝟙 A) b F up
  map_add' f g := by
    apply tensorCochain_hom_ext
    intro p q n hn x y
    simp only [HomologicalComplex.add_f_apply, ModuleCat.hom_add, LinearMap.add_apply,
      tensorCochainMap_apply_ι_tmul, TensorProduct.tmul_add, map_add]
  map_smul' r f := by
    apply tensorCochain_hom_ext
    intro p q n hn x y
    simp only [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
      tensorCochainMap_apply_ι_tmul, TensorProduct.tmul_smul, map_smul]
    rfl

section Involutions

variable {A B} (σ : A ⟶ A) (τ : B ⟶ B) (hσ : σ ≫ σ = 𝟙 A) (hτ : τ ≫ τ = 𝟙 B)
  (s c : R) (hs : s * s = 1) (hc : c + c = 1)

local notation "T" => tensorCochain A B
local notation "Tₛ" => tensorCochain (involutionCochain σ s) (involutionCochain τ s)

/-- Inclusion of the tensor of the two selected cochain eigensummands. -/
def tensorInvolutionInclusion : Tₛ ⟶ T :=
  mapBifunctorMap (involutionCochainInclusion σ s) (involutionCochainInclusion τ s) F up

private def tensorInvolutionProjection : T ⟶ Tₛ :=
  mapBifunctorMap (involutionCochainProjection σ s hσ c hs)
    (involutionCochainProjection τ s hτ c hs) F up

include hc in
private lemma tensorInvolutionInclusion_projection :
    tensorInvolutionInclusion σ τ s ≫ tensorInvolutionProjection σ τ hσ hτ s c hs = 𝟙 (Tₛ) := by
  unfold tensorInvolutionInclusion tensorInvolutionProjection
  rw [FieldKunneth.mapBifunctorMap_comp, involutionCochainInclusion_projection _ _ _ _ _ hc,
    involutionCochainInclusion_projection _ _ _ _ _ hc, FieldKunneth.mapBifunctorMap_id]

/-- The submodule where both factor involutions act by the scalar `s`. -/
abbrev tensorHomologyInvolutionPart (n : ℕ) : Submodule R ((T).homology n) :=
  involutionPart (homologyMap (tensorFirstEnd A B σ) n).hom s ⊓
    involutionPart (homologyMap (tensorSecondEnd A B τ) n).hom s

private theorem projector_fixed_iff {M : ModuleCat.{u} R} (S : M →ₗ[R] M)
    (hS : Function.Involutive S) (s c : R) (hs : s * s = 1) (hc : c + c = 1) (x : M) :
    (c • (LinearMap.id + s • S) : M →ₗ[R] M) x = x ↔ x ∈ involutionPart S s := by
  let q := involutionProjector S hS s c hs
  change (q x).val = x ↔ _
  constructor
  · intro h
    exact h ▸ (q x).property
  · intro hx
    let z : involutionPart S s := ⟨x, hx⟩
    exact congrArg Subtype.val (LinearMap.congr_fun (involutionProjector_subtype S hS s c hs hc) z)

include hσ hτ hs hc in
private theorem tensorInvolutionInclusion_range (n : ℕ) :
    (homologyMap (tensorInvolutionInclusion σ τ s) n).hom.range =
      tensorHomologyInvolutionPart σ τ s n := by
  let i₁ := involutionCochainInclusion σ s
  let i₂ := involutionCochainInclusion τ s
  let p₁ := involutionCochainProjection σ s hσ c hs
  let p₂ := involutionCochainProjection τ s hτ c hs
  let i := tensorInvolutionInclusion σ τ s
  let p := tensorInvolutionProjection σ τ hσ hτ s c hs
  let P₁ := tensorFirstEnd A B (p₁ ≫ i₁)
  let P₂ := tensorSecondEnd A B (p₂ ≫ i₂)
  let S₁ := tensorFirstEnd A B σ
  let S₂ := tensorSecondEnd A B τ
  have h₁ : i₁ ≫ p₁ = 𝟙 _ := involutionCochainInclusion_projection σ s hσ c hs hc
  have h₂ : i₂ ≫ p₂ = 𝟙 _ := involutionCochainInclusion_projection τ s hτ c hs hc
  have hP₁ : homologyMap P₁ n = c • (𝟙 _ + s • homologyMap S₁ n) := by
    change homologyMap (tensorFirstEnd A B (p₁ ≫ i₁)) n = _
    rw [show p₁ ≫ i₁ = c • (𝟙 A + s • σ) from involutionCochainProjection_inclusion σ s hσ c hs,
      map_smul, map_add, map_smul, homologyMap_smul_eq, homologyMap_add, homologyMap_smul_eq]
    rw [show tensorFirstEnd A B (𝟙 A) = 𝟙 _ from FieldKunneth.mapBifunctorMap_id F up A B,
      homologyMap_id]
  have hP₂ : homologyMap P₂ n = c • (𝟙 _ + s • homologyMap S₂ n) := by
    change homologyMap (tensorSecondEnd A B (p₂ ≫ i₂)) n = _
    rw [show p₂ ≫ i₂ = c • (𝟙 B + s • τ) from involutionCochainProjection_inclusion τ s hτ c hs,
      map_smul, map_add, map_smul, homologyMap_smul_eq, homologyMap_add, homologyMap_smul_eq]
    rw [show tensorSecondEnd A B (𝟙 B) = 𝟙 _ from FieldKunneth.mapBifunctorMap_id F up A B,
      homologyMap_id]
  have hS₁ : S₁ ≫ S₁ = 𝟙 _ := by
    change mapBifunctorMap σ (𝟙 B) F up ≫ mapBifunctorMap σ (𝟙 B) F up = _
    rw [FieldKunneth.mapBifunctorMap_comp, hσ, Category.id_comp, FieldKunneth.mapBifunctorMap_id]
  have hS₂ : S₂ ≫ S₂ = 𝟙 _ := by
    change mapBifunctorMap (𝟙 A) τ F up ≫ mapBifunctorMap (𝟙 A) τ F up = _
    rw [FieldKunneth.mapBifunctorMap_comp, hτ, Category.id_comp, FieldKunneth.mapBifunctorMap_id]
  have hQ₁ (x : (T).homology n) : (homologyMap P₁ n).hom x = x ↔
      x ∈ involutionPart (homologyMap S₁ n).hom s := by
    rw [hP₁]
    exact projector_fixed_iff _ (homologyInvolution_involutive S₁ hS₁ n) s c hs hc x
  have hQ₂ (x : (T).homology n) : (homologyMap P₂ n).hom x = x ↔
      x ∈ involutionPart (homologyMap S₂ n).hom s := by
    rw [hP₂]
    exact projector_fixed_iff _ (homologyInvolution_involutive S₂ hS₂ n) s c hs hc x
  change (homologyMap i n).hom.range = _
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hi₁ : i ≫ P₁ = i := by
      change mapBifunctorMap i₁ i₂ F up ≫ mapBifunctorMap (p₁ ≫ i₁) (𝟙 B) F up = _
      rw [FieldKunneth.mapBifunctorMap_comp, ← Category.assoc i₁, h₁, Category.id_comp, Category.comp_id]
      rfl
    have hi₂ : i ≫ P₂ = i := by
      change mapBifunctorMap i₁ i₂ F up ≫ mapBifunctorMap (𝟙 A) (p₂ ≫ i₂) F up = _
      rw [FieldKunneth.mapBifunctorMap_comp, ← Category.assoc i₂, h₂, Category.id_comp, Category.comp_id]
      rfl
    have h (P : T ⟶ T) (hP : i ≫ P = i) :
        (homologyMap P n).hom ((homologyMap i n).hom y) = (homologyMap i n).hom y := by
      have hw : homologyMap i n ≫ homologyMap P n = homologyMap i n := by
        rw [← homologyMap_comp, hP]
      exact ConcreteCategory.congr_hom hw y
    exact ⟨(hQ₁ _).mp (h P₁ hi₁), (hQ₂ _).mp (h P₂ hi₂)⟩
  · rintro ⟨hx₁, hx₂⟩
    apply (mem_range_homologyMap_retract i p (tensorInvolutionInclusion_projection σ τ hσ hτ s c hs hc)
      n x).mpr
    have hp : p ≫ i = P₁ ≫ P₂ := by
      change mapBifunctorMap p₁ p₂ F up ≫ mapBifunctorMap i₁ i₂ F up =
        mapBifunctorMap (p₁ ≫ i₁) (𝟙 B) F up ≫ mapBifunctorMap (𝟙 A) (p₂ ≫ i₂) F up
      rw [FieldKunneth.mapBifunctorMap_comp, FieldKunneth.mapBifunctorMap_comp,
        Category.comp_id, Category.id_comp]
    rw [hp, homologyMap_comp]
    change (homologyMap P₂ n).hom ((homologyMap P₁ n).hom x) = x
    rw [(hQ₁ x).mpr hx₁, (hQ₂ x).mpr hx₂]

/-- The tensor of the two eigensubcomplexes computes the eigensummand for
each factor involution on the cohomology of the ambient tensor complex. -/
def tensorInvolutionHomologyEquiv (n : ℕ) :
    (Tₛ).homology n ≃ₗ[R] tensorHomologyInvolutionPart σ τ s n :=
  (LinearEquiv.ofInjective (homologyMap (tensorInvolutionInclusion σ τ s) n).hom
    (injective_homologyMap_of_retract (tensorInvolutionInclusion σ τ s)
      (tensorInvolutionProjection σ τ hσ hτ s c hs)
      (tensorInvolutionInclusion_projection σ τ hσ hτ s c hs hc) n)).trans
    (LinearEquiv.ofEq _ _ (tensorInvolutionInclusion_range σ τ hσ hτ s c hs hc n))

lemma tensorInvolutionHomologyEquiv_val (n : ℕ) (x : (Tₛ).homology n) :
    (tensorInvolutionHomologyEquiv σ τ hσ hτ s c hs hc n x).val =
      (homologyMap (tensorInvolutionInclusion σ τ s) n).hom x := rfl

end Involutions

end Langlands.Cohomology.ModuleComplex
