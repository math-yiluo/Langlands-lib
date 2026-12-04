import Langlands.Sheaf.Equivariant.SmoothFormDescent
import Langlands.Cohomology.TopologicalDerivedSections
import Mathlib.Algebra.Homology.Single
import Mathlib.Topology.Sheaves.Functors

/-! # The de Rham complex of descended smooth forms -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology Set
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Sheaf.Equivariant.SmoothFormComplex

open LocalSectionDescent SmoothFormDescent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
  {T : Type} [TopologicalSpace T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {Y : TopCat.{0}} (p : Space s T ⟶ Y) {L : Type} (inv : L → E → E)
  (coeff : L → F →L[ℂ] F) (RT : L → T → T → Prop)
  (hr : ∀ (k : L) (x y : Space s T), labelRel inv RT k x y → p x = p y)

variable (hinv : ∀ k, ContDiffOn ℝ ∞ (inv k) s)

section Sheaves

/-- The sheaf on `Y` of smooth `q`-forms on the cover `s × T` satisfying the transformation law
`f y = coeff k ∘ (inv k)^* (f x)` along labelled pairs. -/
def formSheaf (q : ℕ) : TopCat.Sheaf (ModuleCat.{0} ℂ) Y :=
  sheaf p (forms (F := F) s T hs q) (labelRel inv RT)
    (fun k _ y => transform inv coeff q k y) hr

theorem formSheaf_obj (q : ℕ) :
    (formSheaf hs p inv coeff RT hr q).obj =
      presheaf p (forms (F := F) s T hs q) (labelRel inv RT)
        (fun k _ y => transform inv coeff q k y) :=
  rfl

/-- The sheaf on `Y` of locally constant functions on the cover with `f y = coeff k (f x)`
along labelled pairs. It is the coefficient local system only under further geometric
hypotheses, such as a free and properly discontinuous action; in general it need not be locally
constant on `Y`. -/
def locallyConstantSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) Y :=
  sheaf p (locallyConstant (F := F) s T) (labelRel inv RT) (fun k _ _ => (coeff k).toLinearMap) hr

/-- The exterior derivative as a morphism of sheaves of forms. -/
def formDifferential (q : ℕ) :
    formSheaf hs p inv coeff RT hr q ⟶ formSheaf hs p inv coeff RT hr (q + 1) :=
  ObjectProperty.homMk (presheafHom p (forms (F := F) s T hs q) (labelRel inv RT)
    (fun k _ y => transform inv coeff q k y) (forms (F := F) s T hs (q + 1))
    (fun k _ y => transform inv coeff (q + 1) k y) (derivHom hs q)
    (fun h f x => formDeriv_restrict hs h f.1 x)
    (fun _ f k x y hxy => formDeriv_transform inv coeff RT hs hinv f.2.1
      (fun k x y h => f.2.2 k x y h) k x y hxy))

theorem formDifferential_app_apply (q : ℕ) (V : (Opens Y)ᵒᵖ)
    (f : sections p (forms (F := F) s T hs q) (labelRel inv RT)
      (fun k _ y => transform inv coeff q k y) V.unop) :
    (((formDifferential hs p inv coeff RT hr hinv q).hom.app V).hom f).1 =
      formDeriv _ f.1 :=
  rfl

theorem formDifferential_comp (q : ℕ) :
    formDifferential hs p inv coeff RT hr hinv q ≫
      formDifferential hs p inv coeff RT hr hinv (q + 1) = 0 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact formDeriv_formDeriv f.2.1

/-- The de Rham complex of sheaves of smooth forms. -/
def formComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℂ) Y) ℕ :=
  CochainComplex.of (formSheaf hs p inv coeff RT hr) (formDifferential hs p inv coeff RT hr hinv)
    (formDifferential_comp hs p inv coeff RT hr hinv)

theorem formComplex_X (q : ℕ) :
    (formComplex hs p inv coeff RT hr hinv).X q = formSheaf hs p inv coeff RT hr q :=
  rfl

theorem formComplex_d (q : ℕ) :
    (formComplex hs p inv coeff RT hr hinv).d q (q + 1) =
      formDifferential hs p inv coeff RT hr hinv q :=
  CochainComplex.of_d _ _ q

/-- The inclusion of the equivariant locally constant functions into the sheaf of smooth
`0`-forms. -/
def augmentation : locallyConstantSheaf p inv coeff RT hr ⟶ formSheaf hs p inv coeff RT hr 0 :=
  ObjectProperty.homMk (presheafHom p (locallyConstant (F := F) s T) (labelRel inv RT)
    (fun k _ _ => (coeff k).toLinearMap) (forms (F := F) s T hs 0)
    (fun k _ y => transform inv coeff 0 k y) (augment hs)
    (fun _ _ _ => rfl)
    (fun _ f k x y hxy => by
      change constForm (f.1 y) = transform inv coeff 0 k y.1 (constForm (f.1 x))
      rw [transform_constForm, f.2.2 k x y hxy]
      rfl))

theorem augmentation_app_apply (V : (Opens Y)ᵒᵖ)
    (f : sections p (locallyConstant (F := F) s T) (labelRel inv RT)
      (fun k _ _ => (coeff k).toLinearMap) V.unop) (x : (Opens.map p).obj V.unop) :
    (((augmentation hs p inv coeff RT hr).hom.app V).hom f).1 x = constForm (f.1 x) :=
  rfl

theorem augmentation_comp :
    augmentation hs p inv coeff RT hr ≫ formDifferential hs p inv coeff RT hr hinv 0 = 0 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact formDeriv_constForm hs f.2.1

/-- The augmentation of the de Rham complex, as a cochain map from the sheaf of equivariant
locally constant functions placed in degree zero. -/
def resolution :
    (CochainComplex.single₀ _).obj (locallyConstantSheaf p inv coeff RT hr) ⟶
      formComplex hs p inv coeff RT hr hinv :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨augmentation hs p inv coeff RT hr, by
    rw [formComplex_d hs p inv coeff RT hr hinv 0]
    exact augmentation_comp hs p inv coeff RT hr hinv⟩

theorem resolution_f_zero :
    (resolution hs p inv coeff RT hr hinv).f 0 = augmentation hs p inv coeff RT hr :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

end Sheaves

section Pullback

variable {T' : Type} [TopologicalSpace T'] {Y' : TopCat.{0}} (p' : Space s T' ⟶ Y')
  {L' : Type} (inv' : L' → E → E) (coeff' : L' → F →L[ℂ] F) (RT' : L' → T' → T' → Prop)
  (hr' : ∀ (k : L') (x y : Space s T'), labelRel inv' RT' k x y → p' x = p' y)
  {θ : T' → T} (hθ : Continuous θ) (σ : Y' ⟶ Y)

/-- The map `id × θ : s × T' → s × T`. -/
def prodMap : Space s T' ⟶ Space s T :=
  TopCat.ofHom ⟨fun x => (x.1, θ x.2), continuous_fst.prodMk (hθ.comp continuous_snd)⟩

omit [NormedSpace ℝ E] in
theorem prodMap_apply (x : Space s T') : prodMap hθ x = (x.1, θ x.2) :=
  rfl

variable (hts : prodMap hθ ≫ p = p' ≫ σ)
  (hlab : ∀ (k' : L') (t₁ t₂ : T'), RT' k' t₁ t₂ →
    ∃ k : L, RT k (θ t₁) (θ t₂) ∧ inv' k' = inv k ∧ coeff' k' = coeff k)

omit [NormedSpace ℝ E] in
include hts in
theorem prodMap_mem {V : Opens Y} (z : Space s T')
    (hz : z ∈ (Opens.map p').obj ((Opens.map σ).obj V)) :
    ((z.1, θ z.2) : s × T) ∈ (Opens.map p).obj V := by
  change p (prodMap hθ z) ∈ V
  have h := congrArg (fun φ => φ z) (congrArg (fun φ => φ.hom) hts)
  simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at h
  rw [h]
  exact hz

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
include hlab in
private theorem labelRel_prodMap (k' : L') (x y : Space s T') (h : labelRel inv' RT' k' x y) :
    ∃ k : L, labelRel inv RT k (prodMap hθ x) (prodMap hθ y) ∧ inv' k' = inv k ∧
      coeff' k' = coeff k := by
  obtain ⟨k, hk, hi, hc⟩ := hlab k' x.2 y.2 h.2
  refine ⟨k, ⟨?_, hk⟩, hi, hc⟩
  change x.1.1 = inv k y.1.1
  rw [← hi]
  exact h.1

private theorem transform_congr {k' : L'} {k : L} (hi : inv' k' = inv k)
    (hc : coeff' k' = coeff k) (q : ℕ) (y : Space s T') :
    transform inv' coeff' q k' y = transform inv coeff q k (prodMap hθ y) := by
  apply LinearMap.ext
  intro η
  ext v
  rw [transform_apply, transform_apply, hi, hc]
  rfl

/-- Pullback of forms along `id × θ`, as a morphism into the direct image along `σ`. -/
def formPullback (q : ℕ) :
    formSheaf hs p inv coeff RT hr q ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σ).obj (formSheaf hs p' inv' coeff' RT' hr' q) :=
  ObjectProperty.homMk (pullbackHom p (forms (F := F) s T hs q) (labelRel inv RT)
    (fun k _ y => transform inv coeff q k y) p' (forms (F := F) s T' hs q) (labelRel inv' RT')
    (fun k _ y => transform inv' coeff' q k y) (prodMap hθ) σ hts
    (fun _ _ h _ hf => IsSmooth.comp_prodMap hs hθ h hf)
    (fun k' x y h => by
      obtain ⟨k, hk, hi, hc⟩ := labelRel_prodMap inv coeff RT inv' coeff' RT' hθ hlab k' x y h
      exact ⟨k, hk, transform_congr inv coeff inv' coeff' hθ hi hc q y⟩))

/-- Pullback of locally constant functions along `id × θ`. -/
def locallyConstantSheafPullback :
    locallyConstantSheaf p inv coeff RT hr ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σ).obj
        (locallyConstantSheaf p' inv' coeff' RT' hr') :=
  ObjectProperty.homMk (pullbackHom p (locallyConstant (F := F) s T) (labelRel inv RT)
    (fun k _ _ => (coeff k).toLinearMap) p' (locallyConstant (F := F) s T') (labelRel inv' RT')
    (fun k _ _ => (coeff' k).toLinearMap) (prodMap hθ) σ hts
    (fun O O' h _ hf => hf.comp_continuous
      (Continuous.subtype_mk ((prodMap hθ).hom.continuous.comp continuous_subtype_val) _))
    (fun k' x y h => by
      obtain ⟨k, hk, _, hc⟩ := labelRel_prodMap inv coeff RT inv' coeff' RT' hθ hlab k' x y h
      exact ⟨k, hk, by rw [hc]⟩))

variable (hinv' : ∀ k, ContDiffOn ℝ ∞ (inv' k) s)

/-- Pullback of forms along `id × θ` commutes with the exterior derivative. -/
theorem formPullback_comp_formDifferential (q : ℕ) :
    formPullback hs p inv coeff RT hr p' inv' coeff' RT' hr' hθ σ hts hlab q ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σ).map
        (formDifferential hs p' inv' coeff' RT' hr' hinv' q) =
    formDifferential hs p inv coeff RT hr hinv q ≫
      formPullback hs p inv coeff RT hr p' inv' coeff' RT' hr' hθ σ hts hlab (q + 1) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  exact formDeriv_comp_prodMap hs (θ := θ)
    (fun z hz => prodMap_mem p p' hθ σ hts (V := V.unop) z hz) f.1 x

/-- Pullback along `id × θ` as a cochain map from the de Rham complex on `Y` to the degreewise
direct image of the de Rham complex on `Y'`. -/
def formComplexPullback :
    formComplex hs p inv coeff RT hr hinv ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σ).mapHomologicalComplex _).obj
        (formComplex hs p' inv' coeff' RT' hr' hinv') where
  f q := formPullback hs p inv coeff RT hr p' inv' coeff' RT' hr' hθ σ hts hlab q
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [Functor.mapHomologicalComplex_obj_d, formComplex_d, formComplex_d]
    exact formPullback_comp_formDifferential hs p inv coeff RT hr hinv p' inv' coeff' RT' hr'
      hθ σ hts hlab hinv' i

theorem formComplexPullback_f (q : ℕ) :
    (formComplexPullback hs p inv coeff RT hr hinv p' inv' coeff' RT' hr' hθ σ hts hlab
      hinv').f q = formPullback hs p inv coeff RT hr p' inv' coeff' RT' hr' hθ σ hts hlab q :=
  rfl

/-- The pullback of forms lies over the pullback of the equivariant locally constant functions. -/
theorem resolution_comp_formComplexPullback :
    (resolution hs p inv coeff RT hr hinv).f 0 ≫
        (formComplexPullback hs p inv coeff RT hr hinv p' inv' coeff' RT' hr' hθ σ hts hlab
          hinv').f 0 =
      locallyConstantSheafPullback p inv coeff RT hr p' inv' coeff' RT' hr' hθ σ hts hlab ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σ).map
          ((resolution hs p' inv' coeff' RT' hr' hinv').f 0) := by
  rw [resolution_f_zero, resolution_f_zero, formComplexPullback_f]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rfl

end Pullback

end Langlands.Sheaf.Equivariant.SmoothFormComplex
