import Langlands.Representation.Aubert.General.BlockFunctor
import Langlands.Representation.Aubert.FiniteLengthCutComplex
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Assembly of smooth functors on finitely many components -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
universe uG uI uV

namespace Langlands.SmoothRep
open Aubert.FiniteProduct

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I]

/-- The pointwise product of a finite family of smooth representations. -/
def finiteProductObject (A : I → SmoothRep.{0,uG,max uI uV} ℂ G) : SmoothRep.{0,uG,max uI uV} ℂ G :=
  of (Aubert.FiniteProduct.representation fun i => (A i).representation)
    (Aubert.FiniteProduct.isSmooth _ fun i => (A i).isSmooth)

variable {A B D : I → SmoothRep.{0,uG,max uI uV} ℂ G}

/-- Evaluation on one factor. -/
def finiteProductProj (A : I → SmoothRep.{0,uG,max uI uV} ℂ G) (i : I) : finiteProductObject A ⟶ A i :=
  ofHom (evaluation (fun j => (A j).representation) i)

theorem finiteProduct_ext {X : SmoothRep.{0,uG,max uI uV} ℂ G} {f g : X ⟶ finiteProductObject A}
    (he : ∀ i, f ≫ finiteProductProj A i = g ≫ finiteProductProj A i) : f = g := by
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  funext i
  exact congrArg (fun t => hom t x) (he i)

/-- The map of products obtained by acting in each coordinate. -/
def finiteProductMap (f : ∀ i, A i ⟶ B i) : finiteProductObject A ⟶ finiteProductObject B :=
  ofHom {
    toLinearMap := LinearMap.pi fun i => (hom (f i)).toLinearMap.comp (LinearMap.proj i)
    isIntertwining' g := by
      apply LinearMap.ext
      intro x
      funext i
      exact LinearMap.congr_fun ((hom (f i)).isIntertwining' g) (x i) }

@[reassoc] theorem finiteProductMap_proj (f : ∀ i, A i ⟶ B i) (i : I) :
    finiteProductMap f ≫ finiteProductProj B i = finiteProductProj A i ≫ f i := rfl

theorem finiteProductObject_hasFiniteLength (hA : ∀ i, (A i).HasFiniteLength) :
    (finiteProductObject A).HasFiniteLength :=
  finiteLength (fun i => (A i).representation) hA

theorem finiteProductMap_isShortExact (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ D i)
    (he : ∀ i, IsShortExact (hom (f i)) (hom (g i))) :
    IsShortExact (hom (finiteProductMap f)) (hom (finiteProductMap g)) := by
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · intro x y e
    funext i
    exact (he i).1 (congrFun e i)
  · intro z
    exact ⟨fun i => ((he i).2.1 (z i)).choose,
      funext fun i => ((he i).2.1 (z i)).choose_spec⟩
  · rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    exact LinearMap.mem_ker.mp ((he i).2.2.le ⟨x i, rfl⟩)
  · intro y hy
    change hom (finiteProductMap g) y = 0 at hy
    have hm (i : I) : ∃ x, hom (f i) x = y i :=
      (he i).2.2.ge (LinearMap.mem_ker.mpr (congrFun hy i))
    exact ⟨fun i => (hm i).choose, funext fun i => (hm i).choose_spec⟩

variable [DecidableEq I] (i : I)

/-- Projection is an isomorphism if all the other components vanish. -/
def finiteProductProjIso (A : I → SmoothRep.{0,uG,max uI uV} ℂ G) (hz : ∀ j, i ≠ j → 𝟙 (A j) = 0) :
    finiteProductObject A ≅ A i := by
  let π := finiteProductProj A i
  have : Mono π := (mono_iff_injective π).mpr (by
    intro x y e
    funext j
    by_cases h : i = j
    · subst j
      exact e
    · have zero (v : A j) : v = 0 := congrArg (fun t => hom t v) (hz j h)
      exact (zero (x j)).trans (zero (y j)).symm)
  have : Epi π := (epi_iff_surjective π).mpr (by
    intro x
    exact ⟨Pi.single i x, by
      change (Pi.single i x : ∀ j, A j) i = x
      simp⟩)
  have := isIso_of_mono_of_epi π
  exact asIso π

variable {P : I → ObjectProperty (SmoothRep.{0, uG, max uI uV} ℂ G)}
  (hP : Renard.IsCategoryDecomposition P)
  (F : I → SmoothRep.{0,uG,max uI uV} ℂ G ⥤ SmoothRep.{0,uG,max uI uV} ℂ G)

/-- Apply `F i` to the `i`-component and take the finite product. -/
def blockAssembly : SmoothRep.{0,uG,max uI uV} ℂ G ⥤ SmoothRep.{0,uG,max uI uV} ℂ G where
  obj X := finiteProductObject fun i => (F i).obj ((blockFunctor hP i).obj X)
  map f := finiteProductMap fun i => (F i).map ((blockFunctor hP i).map f)
  map_id X := by
    apply finiteProduct_ext
    intro i
    rw [finiteProductMap_proj, (blockFunctor hP i).map_id, (F i).map_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply finiteProduct_ext
    intro i
    rw [finiteProductMap_proj, Category.assoc, finiteProductMap_proj, finiteProductMap_proj_assoc,
      Functor.map_comp, Functor.map_comp]

instance blockAssembly_additive [∀ i, (F i).Additive] : (blockAssembly hP F).Additive where
  map_add {_ _} f g := by
    apply finiteProduct_ext
    intro i
    dsimp only [blockAssembly]
    erw [finiteProductMap_proj, Preadditive.add_comp, finiteProductMap_proj,
      finiteProductMap_proj, Functor.map_add, Functor.map_add, Preadditive.comp_add]

instance blockAssembly_linear [∀ i, (F i).Linear ℂ] : (blockAssembly hP F).Linear ℂ where
  map_smul f c := by
    apply finiteProduct_ext
    intro i
    dsimp only [blockAssembly]
    erw [finiteProductMap_proj, Linear.smul_comp, finiteProductMap_proj,
      Functor.map_smul, Functor.map_smul, Linear.comp_smul]

theorem blockAssembly_preservesFiniteLength (hf : ∀ i, PreservesFiniteLength (F i)) :
    PreservesFiniteLength (blockAssembly hP F) := by
  intro X hX
  exact finiteProductObject_hasFiniteLength (A := fun i => (F i).obj ((blockFunctor hP i).obj X))
    (fun i => hf i _ (blockFunctor_preservesFiniteLength hP i X hX))

/-- The rightmost term of each component sequence belongs to its prescribed block. -/
theorem blockAssembly_preservesShortExact
    (he : ∀ i {X Y Z : SmoothRep.{0,uG,max uI uV} ℂ G} (f : X ⟶ Y) (g : Y ⟶ Z),
      X.HasFiniteLength → Y.HasFiniteLength → Z.HasFiniteLength → IsShortExact (hom f) (hom g) →
      P i Z → IsShortExact (hom ((F i).map f)) (hom ((F i).map g))) :
    PreservesFiniteLengthShortExact (blockAssembly hP F) := by
  intro X Y Z f g hX hY hZ hfg
  exact finiteProductMap_isShortExact
    (fun i => (F i).map ((blockFunctor hP i).map f))
    (fun i => (F i).map ((blockFunctor hP i).map g))
    (fun i => he i _ _ (blockFunctor_preservesFiniteLength hP i X hX)
      (blockFunctor_preservesFiniteLength hP i Y hY) (blockFunctor_preservesFiniteLength hP i Z hZ)
      (blockFunctor_map_isShortExact hP i f g hfg) (blockObject_mem hP i Z))

/-- On the `i`-th block the product recovers `F i`. -/
def blockAssemblyIso [∀ i, (F i).Additive] {X : SmoothRep.{0,uG,max uI uV} ℂ G} (hX : P i X) :
    (blockAssembly hP F).obj X ≅ (F i).obj X :=
  finiteProductProjIso i (fun j => (F j).obj ((blockFunctor hP j).obj X))
    (fun j hij => by rw [← (F j).map_id, block_id_zero_of_ne hP j hij hX, Functor.map_zero]) ≪≫
  (F i).mapIso (blockIso hP i hX)

theorem blockAssemblyIso_natural [∀ i, (F i).Additive] {X Y : SmoothRep.{0,uG,max uI uV} ℂ G} (hX : P i X) (hY : P i Y)
    (f : X ⟶ Y) : (blockAssembly hP F).map f ≫ (blockAssemblyIso i hP F hY).hom =
      (blockAssemblyIso i hP F hX).hom ≫ (F i).map f := by
  change finiteProductMap (fun j => (F j).map ((blockFunctor hP j).map f)) ≫
      finiteProductProj (fun j => (F j).obj ((blockFunctor hP j).obj Y)) i ≫
      (F i).map (blockIn hP i Y) =
    (finiteProductProj (fun j => (F j).obj ((blockFunctor hP j).obj X)) i ≫
      (F i).map (blockIn hP i X)) ≫ (F i).map f
  erw [finiteProductMap_proj_assoc, Category.assoc, ← Functor.map_comp, blockIn_natural,
    Functor.map_comp]

theorem blockAssembly_irreducible [∀ i, (F i).Additive] {X : SmoothRep.{0,uG,max uI uV} ℂ G} (hX : P i X)
    (hirr : ((F i).obj X).IsIrreducible) : ((blockAssembly hP F).obj X).IsIrreducible :=
  isIrreducible_of_iso (blockAssemblyIso i hP F hX).symm hirr

end Langlands.SmoothRep
