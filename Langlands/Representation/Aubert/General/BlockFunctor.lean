import Langlands.Representation.Category.DecompositionCentralProjectors
import Langlands.Representation.Aubert.General.FiniteLengthAction

/-! # Exact component functors for a decomposition of smooth representations -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
universe uG uI uV

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0, uG, uV} ℂ G)}
  (hP : Renard.IsCategoryDecomposition P) (i : I)
  {X Y Z : SmoothRep.{0, uG, uV} ℂ G}

/-- The component at `i` of a chosen coproduct decomposition. -/
def blockObject (X : SmoothRep.{0, uG, uV} ℂ G) := (hP.1 X).choose i

omit [DecidableEq I] in
theorem blockObject_mem (X : SmoothRep.{0, uG, uV} ℂ G) : P i (blockObject hP i X) :=
  (hP.1 X).choose_spec.choose_spec.1 i

/-- Inclusion from the `i`-component. -/
def blockIn (X : SmoothRep.{0, uG, uV} ℂ G) : blockObject hP i X ⟶ X :=
  (hP.1 X).choose_spec.choose i

/-- Projection onto the `i`-component. -/
def blockProj (X : SmoothRep.{0, uG, uV} ℂ G) : X ⟶ blockObject hP i X :=
  cofanProjection (hP.1 X).choose_spec.choose_spec.2.some i

@[simp, reassoc] theorem blockIn_proj (X : SmoothRep.{0, uG, uV} ℂ G) :
    blockIn hP i X ≫ blockProj hP i X = 𝟙 _ :=
  inj_cofanProjection_self (hP.1 X).choose_spec.choose_spec.2.some i

theorem blockProj_in (X : SmoothRep.{0, uG, uV} ℂ G) :
    blockProj hP i X ≫ blockIn hP i X = (centralProjector hP i).app X := rfl

private theorem in_map_proj_in (f : X ⟶ Y) :
    (blockIn hP i X ≫ f) ≫ blockProj hP i Y ≫ blockIn hP i Y = blockIn hP i X ≫ f :=
  comp_cofanComponent hP.2 (hP.1 Y).choose_spec.choose_spec.1
    (hP.1 Y).choose_spec.choose_spec.2.some _ i (blockObject_mem hP i X)

/-- Extract the `i`-component of objects and morphisms. -/
def blockFunctor : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uG,uV} ℂ G where
  obj X := blockObject hP i X
  map {X Y} f := blockIn hP i X ≫ f ≫ blockProj hP i Y
  map_id X := by simp
  map_comp {X Y Z} f g := by
    have e := congrArg (fun t => t ≫ g ≫ blockProj hP i Z) (in_map_proj_in hP i f)
    simpa only [Category.assoc] using e.symm

instance blockFunctor_additive : (blockFunctor hP i).Additive where
  map_add {_ _} f g := by
    change blockIn hP i _ ≫ (f + g) ≫ blockProj hP i _ = _
    rw [Preadditive.add_comp, Preadditive.comp_add]
    rfl

instance blockFunctor_linear : (blockFunctor hP i).Linear ℂ where
  map_smul f c := by
    change blockIn hP i _ ≫ (c • f) ≫ blockProj hP i _ = _
    rw [Linear.smul_comp, Linear.comp_smul]
    rfl

@[reassoc] theorem blockIn_natural (f : X ⟶ Y) :
    (blockFunctor hP i).map f ≫ blockIn hP i Y = blockIn hP i X ≫ f := by
  simpa only [blockFunctor, Category.assoc] using in_map_proj_in hP i f

@[reassoc] theorem blockProj_natural (f : X ⟶ Y) :
    blockProj hP i X ≫ (blockFunctor hP i).map f = f ≫ blockProj hP i Y := by
  have e := (centralProjector hP i).naturality f
  change f ≫ blockProj hP i Y ≫ blockIn hP i Y = (blockProj hP i X ≫ blockIn hP i X) ≫ f at e
  simpa only [blockFunctor, Category.assoc, blockIn_proj, Category.comp_id] using
    congrArg (fun t => t ≫ blockProj hP i Y) e.symm

/-- On objects of the selected block, the inclusion is an isomorphism. -/
def blockIso (hX : P i X) : (blockFunctor hP i).obj X ≅ X where
  hom := blockIn hP i X
  inv := blockProj hP i X
  hom_inv_id := blockIn_proj hP i X
  inv_hom_id := centralProjector_app_of_mem hP i X hX

theorem block_id_zero_of_ne {j : I} (hne : j ≠ i) (hX : P j X) :
    𝟙 ((blockFunctor hP i).obj X) = 0 := by
  have hz : blockProj hP i X = 0 := by
    have e := congrArg (fun t => t ≫ blockProj hP i X) (centralProjector_app_of_ne hP i j hne X hX)
    simpa only [← blockProj_in, Category.assoc, blockIn_proj, Category.comp_id, Limits.zero_comp] using e
  rw [show 𝟙 ((blockFunctor hP i).obj X) = blockIn hP i X ≫ blockProj hP i X from
    (blockIn_proj hP i X).symm, hz, Limits.comp_zero]
  rfl

theorem blockFunctor_preservesFiniteLength : PreservesFiniteLength (blockFunctor hP i) := by
  intro X hX
  exact (finiteLengthProperty_stableUnderRetracts (G := G)).of_retract
    (X := blockObject hP i X) ⟨blockIn hP i X, blockProj hP i X, blockIn_proj hP i X⟩ hX

private theorem hom_congr_apply {f g : X ⟶ Y} (e : f = g) (x : X) : hom f x = hom g x := by
  subst g
  rfl

/-- Exactness of component extraction uses only naturality and the retraction. -/
theorem blockFunctor_map_isShortExact (f : X ⟶ Y) (g : Y ⟶ Z)
    (he : IsShortExact (hom f) (hom g)) :
    IsShortExact (hom ((blockFunctor hP i).map f)) (hom ((blockFunctor hP i).map g)) := by
  let F := blockFunctor hP i
  have split (X : SmoothRep.{0,uG,uV} ℂ G) (x : F.obj X) :
      hom (blockProj hP i X) (hom (blockIn hP i X) x) = x :=
    hom_congr_apply (blockIn_proj hP i X) x
  have inc {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ Y) (x : F.obj X) :
      hom (blockIn hP i Y) (hom (F.map f) x) = hom f (hom (blockIn hP i X) x) :=
    hom_congr_apply (blockIn_natural hP i f) x
  have proj {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ Y) (x : X) :
      hom (F.map f) (hom (blockProj hP i X) x) = hom (blockProj hP i Y) (hom f x) :=
    hom_congr_apply (blockProj_natural hP i f) x
  have inj (X : SmoothRep.{0,uG,uV} ℂ G) : Function.Injective (hom (blockIn hP i X)) :=
    Function.LeftInverse.injective (g := hom (blockProj hP i X)) (split X)
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · intro x y hxy
    apply inj X
    apply he.1
    rw [← inc, ← inc, hxy]
  · intro z
    obtain ⟨y, ey⟩ := he.2.1 (hom (blockIn hP i Z) z)
    exact ⟨hom (blockProj hP i Y) y, (proj g y).trans (by rw [ey, split])⟩
  · rintro _ ⟨x, rfl⟩
    change hom (F.map g) (hom (F.map f) x) = 0
    apply inj Z
    rw [inc, inc]
    refine Eq.trans ?_ (map_zero (hom (blockIn hP i Z))).symm
    exact LinearMap.mem_ker.mp (he.2.2.le ⟨hom (blockIn hP i X) x, rfl⟩)
  · intro y hy
    change hom (F.map g) y = 0 at hy
    have hz : hom g (hom (blockIn hP i Y) y) = 0 := by
      rw [← inc, hy]
      exact map_zero (hom (blockIn hP i Z))
    obtain ⟨x, ex⟩ := he.2.2.ge (LinearMap.mem_ker.mpr hz)
    change hom f x = hom (blockIn hP i Y) y at ex
    exact ⟨hom (blockProj hP i X) x, (proj f x).trans (by rw [ex, split])⟩

theorem blockFunctor_preservesShortExact : PreservesFiniteLengthShortExact (blockFunctor hP i) :=
  fun {_ _ _} f g _ _ _ => blockFunctor_map_isShortExact hP i f g

end Langlands.SmoothRep
