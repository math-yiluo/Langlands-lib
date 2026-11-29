import Langlands.Cohomology.CechCochains
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.LinearAlgebra.Pi

/-! # Čech cochains on two families of opens -/

noncomputable section

universe u v w

open CategoryTheory Opposite TopologicalSpace

namespace Langlands.Cohomology.Cech

variable {R : Type u} [CommRing R] {T : TopCat.{v}}
  {I J : Type w} (U : I → Opens T) (V : J → Opens T)
  (F : TopCat.Presheaf (ModuleCat.{u} R) T)

/-- Restriction of sections, linear over the module base ring. -/
abbrev restrictModule {W W' : Opens T} (h : W' ≤ W) :
    F.obj (op W) →ₗ[R] F.obj (op W') :=
  (F.map (homOfLE h).op).hom

@[simp]
lemma restrictModule_self {W : Opens T} (h : W ≤ W) (x : F.obj (op W)) :
    restrictModule F h x = x := by
  change (F.map (𝟙 (op W))).hom x = x
  rw [F.map_id]
  rfl

@[simp]
lemma restrictModule_restrictModule {W W' W'' : Opens T} (h : W' ≤ W) (h' : W'' ≤ W')
    (x : F.obj (op W)) :
    restrictModule F h' (restrictModule F h x) = restrictModule F (h'.trans h) x := by
  simp only [restrictModule, ← ModuleCat.hom_comp, ← LinearMap.comp_apply, ← Functor.map_comp]
  rfl

/-- The linear Čech cochains of a family of opens, indexed by every tuple. -/
abbrev ModuleCochains (p : ℕ) := ∀ s : Fin (p + 1) → I, F.obj (op (inter U s))

/-- The cosimplicial module of Čech cochains of a family of opens. -/
def moduleCosimplicial : CosimplicialObject (ModuleCat.{max u w} R) where
  obj n := ModuleCat.of R (ModuleCochains U F n.len)
  map {_ _} θ := ModuleCat.ofHom <| LinearMap.pi fun s =>
    (restrictModule F (inter_le_comp s θ.toOrderHom)).comp (LinearMap.proj (s ∘ θ.toOrderHom))
  map_id n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    exact restrictModule_self F _ _
  map_comp θ θ' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    exact (restrictModule_restrictModule F _ _ _).symm

/-- The intersection of the two opens specified by tuples in the two families. -/
abbrev productInter {p q : ℕ} (s : Fin p → I) (t : Fin q → J) : Opens T :=
  inter U s ⊓ inter V t

private lemma productInter_le_comp {p q p' q' : ℕ}
    (s : Fin p' → I) (t : Fin q' → J) (θ : Fin p → Fin p') (η : Fin q → Fin q') :
    productInter U V s t ≤ productInter U V (s ∘ θ) (t ∘ η) :=
  inf_le_inf (inter_le_comp s θ) (inter_le_comp t η)

/-- Čech families with independent tuples in the two axes. -/
abbrev BiModuleCochains (p q : ℕ) :=
  ∀ (s : Fin (p + 1) → I) (t : Fin (q + 1) → J), F.obj (op (productInter U V s t))

private def biEvaluation {p q : ℕ} (s : Fin (p + 1) → I) (t : Fin (q + 1) → J) :
    BiModuleCochains U V F p q →ₗ[R] F.obj (op (productInter U V s t)) :=
  (LinearMap.proj (R := R) (φ := fun j : Fin (q + 1) → J => F.obj (op (productInter U V s j))) t).comp
    (LinearMap.proj s)

/-- The bicosimplicial module of Čech cochains on two open families. -/
def productCosimplicial : SimplexCategory × SimplexCategory ⥤ ModuleCat.{max u w} R where
  obj n := ModuleCat.of R (BiModuleCochains U V F n.1.len n.2.len)
  map {_ _} θ := ModuleCat.ofHom <| LinearMap.pi fun s => LinearMap.pi fun t =>
    (restrictModule F (productInter_le_comp U V s t θ.1.toOrderHom θ.2.toOrderHom)).comp
      (biEvaluation U V F (s ∘ θ.1.toOrderHom) (t ∘ θ.2.toOrderHom))
  map_id n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s t
    exact restrictModule_self F _ _
  map_comp θ η := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s t
    exact (restrictModule_restrictModule F _ _ _).symm

/-- A tuple in the cover by paired opens gives the same intersection as
the two projected tuples in the independent families. -/
lemma productInter_diagonal {n : ℕ} (s : Fin n → I × J) :
    productInter U V (Prod.fst ∘ s) (Prod.snd ∘ s) =
      inter (fun ij : I × J => U ij.1 ⊓ V ij.2) s := by
  apply le_antisymm
  · exact le_iInf fun i => inf_le_inf (inter_le_apply _ i) (inter_le_apply _ i)
  · exact le_inf
      (le_iInf fun i => (inter_le_apply s i).trans inf_le_left)
      (le_iInf fun i => (inter_le_apply s i).trans inf_le_right)

private def toPairedCochains (p : ℕ) :
    BiModuleCochains U V F p p →ₗ[R] ModuleCochains (fun ij : I × J => U ij.1 ⊓ V ij.2) F p :=
  LinearMap.pi fun s =>
    (restrictModule F (productInter_diagonal U V s).ge).comp
      (biEvaluation U V F (Prod.fst ∘ s) (Prod.snd ∘ s))

private def fromPairedCochains (p : ℕ) :
    ModuleCochains (fun ij : I × J => U ij.1 ⊓ V ij.2) F p →ₗ[R] BiModuleCochains U V F p p :=
  LinearMap.pi fun s => LinearMap.pi fun t =>
    (restrictModule F (productInter_diagonal U V (fun i => (s i, t i))).le).comp
      (LinearMap.proj (fun i => (s i, t i)))

/-- In each degree the diagonal with separate tuples agrees with the
Čech cochains indexed by tuples of pairs. -/
def pairedCochainsEquiv (p : ℕ) :
    BiModuleCochains U V F p p ≃ₗ[R] ModuleCochains (fun ij : I × J => U ij.1 ⊓ V ij.2) F p :=
  LinearEquiv.ofLinearMap (toPairedCochains U V F p) (fromPairedCochains U V F p)
    (by
      apply LinearMap.ext
      intro x
      funext s
      exact (restrictModule_restrictModule F _ _ _).trans (restrictModule_self F _ _))
    (by
      apply LinearMap.ext
      intro x
      funext s t
      exact (restrictModule_restrictModule F _ _ _).trans (restrictModule_self F _ _))

/-- The diagonal of the bicosimplicial Čech module is the Čech module
of the family of paired opens. -/
def productCosimplicialDiagonalIso :
    Functor.diag SimplexCategory ⋙ productCosimplicial U V F ≅
      moduleCosimplicial (fun ij : I × J => U ij.1 ⊓ V ij.2) F :=
  NatIso.ofComponents (fun n => (pairedCochainsEquiv U V F n.len).toModuleIso)
    (by
      intro m n θ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext s
      exact (restrictModule_restrictModule F _ _ _).trans
        (restrictModule_restrictModule F _ _ _).symm)

variable {F} {G : TopCat.Presheaf (ModuleCat.{u} R) T}

/-- A map of presheaves acts componentwise on the Čech cosimplicial module. -/
def moduleCosimplicialMap (η : F ⟶ G) : moduleCosimplicial U F ⟶ moduleCosimplicial U G where
  app n := ModuleCat.ofHom <| LinearMap.pi fun s =>
    (η.app (op (inter U s))).hom.comp (LinearMap.proj s)
  naturality {_ _} θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    exact ConcreteCategory.congr_hom (η.naturality (homOfLE (inter_le_comp s θ.toOrderHom)).op)
      (x (s ∘ θ.toOrderHom))

/-- A map of presheaves acts componentwise on the bicosimplicial Čech module. -/
def productCosimplicialMap (η : F ⟶ G) : productCosimplicial U V F ⟶ productCosimplicial U V G where
  app n := ModuleCat.ofHom <| LinearMap.pi fun s => LinearMap.pi fun t =>
    (η.app (op (productInter U V s t))).hom.comp (biEvaluation U V F s t)
  naturality {_ _} θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s t
    exact ConcreteCategory.congr_hom
      (η.naturality (homOfLE (productInter_le_comp U V s t θ.1.toOrderHom θ.2.toOrderHom)).op)
      (x (s ∘ θ.1.toOrderHom) (t ∘ θ.2.toOrderHom))

/-- The diagonal isomorphism commutes with maps of presheaves. -/
theorem productCosimplicialDiagonalIso_natural (η : F ⟶ G) :
    Functor.whiskerLeft (Functor.diag SimplexCategory) (productCosimplicialMap U V η) ≫
        (productCosimplicialDiagonalIso U V G).hom =
      (productCosimplicialDiagonalIso U V F).hom ≫
        moduleCosimplicialMap (fun ij : I × J => U ij.1 ⊓ V ij.2) η := by
  ext : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext s
  exact (ConcreteCategory.congr_hom
    (η.naturality (homOfLE (productInter_diagonal U V s).ge).op)
    (x (Prod.fst ∘ s) (Prod.snd ∘ s))).symm

end Langlands.Cohomology.Cech
