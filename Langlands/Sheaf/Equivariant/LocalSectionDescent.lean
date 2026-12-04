import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Descent of equivariant sections satisfying a local condition -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Sheaf.Equivariant.LocalSectionDescent

/-- Submodules of functions on the open sets of `X` that are stable under restriction and
determined locally: a function belongs to the submodule of `O` as soon as every point of `O`
has an open neighbourhood in `O` on which its restriction belongs to the submodule. -/
structure LocalSubmodules (X : TopCat.{0}) (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] where
  /-- The admissible functions on the open set `O`. -/
  carrier (O : Opens X) : Submodule R (O → M)
  restrict {O O' : Opens X} (h : O' ≤ O) {f : O → M} (hf : f ∈ carrier O) :
    (fun x : O' => f ⟨x.1, h x.2⟩) ∈ carrier O'
  isLocal {O : Opens X} (f : O → M)
    (hf : ∀ x : O, ∃ (O' : Opens X) (h : O' ≤ O), x.1 ∈ O' ∧
      (fun z : O' => f ⟨z.1, h z.2⟩) ∈ carrier O') :
    f ∈ carrier O

variable {X Y : TopCat.{0}} {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
  {L : Type} (p : X ⟶ Y) (S : LocalSubmodules X R M) (r : L → X → X → Prop)
  (a : L → X → X → M →ₗ[R] M)

/-- Admissible functions on the inverse image of `V` with the prescribed transformation
`f y = a k x y (f x)` for every labelled pair `r k x y`. -/
def sections (V : Opens Y) : Submodule R ((Opens.map p).obj V → M) where
  carrier := {f | f ∈ S.carrier _ ∧
    ∀ (k : L) (x y : (Opens.map p).obj V), r k x.1 y.1 → f y = a k x.1 y.1 (f x)}
  zero_mem' := ⟨(S.carrier _).zero_mem, fun k _ _ _ => (map_zero _).symm⟩
  add_mem' {f g} hf hg := ⟨(S.carrier _).add_mem hf.1 hg.1, fun k x y h => by
    change f y + g y = a k x.1 y.1 (f x + g x)
    rw [map_add, hf.2 k x y h, hg.2 k x y h]⟩
  smul_mem' c f hf := ⟨(S.carrier _).smul_mem c hf.1, fun k x y h => by
    change c • f y = a k x.1 y.1 (c • f x)
    rw [map_smul, hf.2 k x y h]⟩

/-- Restriction of sections to a smaller open set. -/
def restrict {V W : Opens Y} (h : V ≤ W) : sections p S r a W →ₗ[R] sections p S r a V where
  toFun f := ⟨fun x => f.1 ⟨x.1, h x.2⟩, S.restrict ((Opens.map p).monotone h) f.2.1,
    fun k x y hr => f.2.2 k ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩ hr⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The presheaf of sections with the given local condition and transformation law. -/
def presheaf : TopCat.Presheaf (ModuleCat.{0} R) Y where
  obj V := ModuleCat.of R (sections p S r a V.unop)
  map f := ModuleCat.ofHom (restrict p S r a f.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sections glue, because the condition is local and each labelled pair lies in one
fibre. -/
theorem isSheaf (hr : ∀ (k : L) (x y : X), r k x y → p x = p y) :
    (presheaf p S r a).IsSheaf := by
  classical
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hcover (x : (Opens.map p).obj (iSup U)) : ∃ i, p x.1 ∈ U i :=
    Opens.mem_iSup.mp x.2
  choose idx hidx using hcover
  have hcompat (i j : ι) (x : X) (hi : p x ∈ U i) (hj : p x ∈ U j) :
      (sf i).1 ⟨x, hi⟩ = (sf j).1 ⟨x, hj⟩ :=
    congrArg (fun t : sections p S r a (U i ⊓ U j) => t.1 ⟨x, hi, hj⟩) (hsf i j)
  let f : (Opens.map p).obj (iSup U) → M := fun x => (sf (idx x)).1 ⟨x.1, hidx x⟩
  have hf (x : (Opens.map p).obj (iSup U)) (i : ι) (hi : p x.1 ∈ U i) :
      f x = (sf i).1 ⟨x.1, hi⟩ := hcompat _ _ _ _ _
  have hmem : f ∈ sections p S r a (iSup U) := by
    refine ⟨?_, ?_⟩
    · apply S.isLocal
      intro x
      refine ⟨(Opens.map p).obj (U (idx x)), (Opens.map p).monotone (le_iSup U (idx x)),
        hidx x, ?_⟩
      have he : (fun z : (Opens.map p).obj (U (idx x)) =>
          f ⟨z.1, (Opens.map p).monotone (le_iSup U (idx x)) z.2⟩) = (sf (idx x)).1 := by
        funext z
        exact hf ⟨z.1, (Opens.map p).monotone (le_iSup U (idx x)) z.2⟩ (idx x)
          (show p z.1 ∈ U (idx x) from z.2)
      rw [he]
      exact (sf (idx x)).2.1
    · intro k x y h
      have hy : p y.1 ∈ U (idx x) := hr k x.1 y.1 h ▸ hidx x
      rw [hf y (idx x) hy, hf x (idx x) (hidx x)]
      exact (sf (idx x)).2.2 k ⟨x.1, hidx x⟩ ⟨y.1, hy⟩ h
  refine ⟨⟨f, hmem⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hf ⟨x.1, (le_iSup U i) x.2⟩ i x.2
  · intro s hs
    apply Subtype.ext
    funext x
    exact congrArg (fun t : sections p S r a (U (idx x)) => t.1 ⟨x.1, hidx x⟩) (hs (idx x))

/-- The descended sheaf. -/
def sheaf (hr : ∀ (k : L) (x y : X), r k x y → p x = p y) : TopCat.Sheaf (ModuleCat.{0} R) Y :=
  ⟨presheaf p S r a, isSheaf p S r a hr⟩

@[simp]
theorem sheaf_obj_obj (hr : ∀ (k : L) (x y : X), r k x y → p x = p y) (V : (Opens Y)ᵒᵖ) :
    (sheaf p S r a hr).obj.obj V = ModuleCat.of R (sections p S r a V.unop) := rfl

section Hom

variable {M' : Type} [AddCommGroup M'] [Module R M'] (S' : LocalSubmodules X R M')
  (a' : L → X → X → M' →ₗ[R] M')

/-- A morphism of descended presheaves given by operators on admissible functions over the
open sets of `X` that commute with restriction and preserve the transformation laws. -/
def presheafHom (D : ∀ O : Opens X, S.carrier O →ₗ[R] S'.carrier O)
    (hres : ∀ {O O' : Opens X} (h : O' ≤ O) (f : S.carrier O) (x : O'),
      (D O' ⟨_, S.restrict h f.2⟩).1 x = (D O f).1 ⟨x.1, h x.2⟩)
    (hequiv : ∀ (V : Opens Y) (f : sections p S r a V) (k : L)
      (x y : (Opens.map p).obj V), r k x.1 y.1 →
      (D _ ⟨f.1, f.2.1⟩).1 y = a' k x.1 y.1 ((D _ ⟨f.1, f.2.1⟩).1 x)) :
    presheaf p S r a ⟶ presheaf p S' r a' where
  app V := ModuleCat.ofHom
    { toFun := fun f => ⟨(D _ ⟨f.1, f.2.1⟩).1, (D _ ⟨f.1, f.2.1⟩).2, hequiv V.unop f⟩
      map_add' := fun f g => by
        apply Subtype.ext
        change (D _ (⟨f.1, f.2.1⟩ + ⟨g.1, g.2.1⟩)).1 = _
        rw [map_add]
        rfl
      map_smul' := fun c f => by
        apply Subtype.ext
        change (D _ (c • ⟨f.1, f.2.1⟩)).1 = _
        rw [map_smul]
        rfl }
  naturality {V W} h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact (hres ((Opens.map p).monotone h.unop.le) ⟨f.1, f.2.1⟩ x)

@[simp]
theorem presheafHom_app_apply (D : ∀ O : Opens X, S.carrier O →ₗ[R] S'.carrier O) (hres hequiv)
    (V : (Opens Y)ᵒᵖ) (f : sections p S r a V.unop) :
    ((presheafHom p S r a S' a' D hres hequiv).app V).hom f =
      ⟨(D _ ⟨f.1, f.2.1⟩).1, (D _ ⟨f.1, f.2.1⟩).2, hequiv V.unop f⟩ := rfl

end Hom

section Pullback

variable {X' Y' : TopCat.{0}} {M' : Type} [AddCommGroup M'] [Module R M']
  {L' : Type} (p' : X' ⟶ Y') (S' : LocalSubmodules X' R M) (r' : L' → X' → X' → Prop)
  (a' : L' → X' → X' → M →ₗ[R] M) (t : X' ⟶ X) (s : Y' ⟶ Y) (hts : t ≫ p = p' ≫ s)

include hts in
private theorem mem_preimage {V : Opens Y} (x : (Opens.map p').obj ((Opens.map s).obj V)) :
    t x.1 ∈ (Opens.map p).obj V := by
  change p (t x.1) ∈ V
  have := congrArg (fun φ => φ x.1) (congrArg (fun φ => φ.hom) hts)
  simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at this
  rw [this]
  exact x.2

/-- Precomposition with a map `t` of covering spaces lying over `s` sends sections over `V`
to sections over the inverse image of `V`, when admissible functions pull back to admissible
functions and every labelled pair upstairs maps to a labelled pair with the same
transformation. -/
def pullbackHom
    (hS : ∀ (O : Opens X) (O' : Opens X') (h : ∀ x ∈ O', t x ∈ O) (f : O → M),
      f ∈ S.carrier O → (fun x : O' => f ⟨t x.1, h x.1 x.2⟩) ∈ S'.carrier O')
    (hr : ∀ (k' : L') (x y : X'), r' k' x y → ∃ k : L, r k (t x) (t y) ∧ a' k' x y = a k (t x) (t y)) :
    presheaf p S r a ⟶ (TopCat.Presheaf.pushforward _ s).obj (presheaf p' S' r' a') where
  app V := ModuleCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 ⟨t x.1, mem_preimage p p' t s hts x⟩,
        hS _ _ (fun x hx => mem_preimage p p' t s hts ⟨x, hx⟩) _ f.2.1,
        fun k' x y h => by
          obtain ⟨k, hk, ha⟩ := hr k' x.1 y.1 h
          rw [ha]
          exact f.2.2 k ⟨t x.1, mem_preimage p p' t s hts x⟩
            ⟨t y.1, mem_preimage p p' t s hts y⟩ hk⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

@[simp]
theorem pullbackHom_app_apply (hS hr) (V : (Opens Y)ᵒᵖ) (f : sections p S r a V.unop)
    (x : (Opens.map p').obj ((Opens.map s).obj V.unop)) :
    (((pullbackHom p S r a p' S' r' a' t s hts hS hr).app V).hom f).1 x =
      f.1 ⟨t x.1, mem_preimage p p' t s hts x⟩ := rfl

end Pullback

end Langlands.Sheaf.Equivariant.LocalSectionDescent
