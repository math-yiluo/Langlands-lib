import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.GroupScheme.TorsorExtension

/-! # Open subtorsors along an open subgroup -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {J K : GroupScheme S}

section Lifts

variable (j : J ⟶ K) [IsOpenImmersion j.hom.hom.left]

/-- A point of `K` with values in the image of the open subgroup, lifted to `J`. -/
def subgroupLift {Z : Over S} (h : Z ⟶ K.X)
    (hh : Set.range h.left ⊆ Set.range j.hom.hom.left) : Z ⟶ J.X :=
  Over.homMk (IsOpenImmersion.lift j.hom.hom.left h.left hh) (by
    rw [← Over.w j.hom.hom, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w h])

@[reassoc (attr := simp)]
lemma subgroupLift_comp {Z : Over S} (h : Z ⟶ K.X)
    (hh : Set.range h.left ⊆ Set.range j.hom.hom.left) :
    subgroupLift j h hh ≫ j.hom.hom = h := by
  ext1
  exact IsOpenImmersion.lift_fac _ _ _

lemma subgroup_cancel {Z : Over S} {g g' : Z ⟶ J.X}
    (h : g ≫ j.hom.hom = g' ≫ j.hom.hom) : g = g' := by
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  exact (cancel_mono j.hom.hom).mp h

end Lifts

section Open

variable (Q : FppfTorsor K) (W : Q.X.left.Opens)

/-- The open subscheme `W` of the torsor, as a scheme over the base. -/
abbrev openOver : Over S := Over.mk (W.ι ≫ Q.X.hom)

/-- The inclusion of the open subscheme into the torsor. -/
abbrev openι : openOver Q W ⟶ Q.X := Over.homMk W.ι rfl

lemma range_comp_openι_subset {Z : Over S} (x : Z ⟶ openOver Q W) :
    Set.range (x ≫ openι Q W).left ⊆ W := by
  rintro _ ⟨z, rfl⟩
  rw [← Scheme.Opens.range_ι W]
  exact ⟨x.left z, rfl⟩

/-- A point with values in `W` factors through the open subscheme. -/
def openLift {Z : Over S} (y : Z ⟶ Q.X) (hy : Set.range y.left ⊆ W) :
    Z ⟶ openOver Q W :=
  Over.homMk (IsOpenImmersion.lift W.ι y.left (by rwa [Scheme.Opens.range_ι])) (by
    change _ ≫ W.ι ≫ Q.X.hom = Z.hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w y])

@[reassoc (attr := simp)]
lemma openLift_openι {Z : Over S} (y : Z ⟶ Q.X) (hy : Set.range y.left ⊆ W) :
    openLift Q W y hy ≫ openι Q W = y := by
  ext1
  exact IsOpenImmersion.lift_fac _ _ _

lemma openι_cancel {Z : Over S} {x y : Z ⟶ openOver Q W}
    (h : x ≫ openι Q W = y ≫ openι Q W) : x = y := by
  have : Mono (openι Q W) := Over.mono_of_mono_left _
  exact (cancel_mono _).mp h

instance : Flat (openOver Q W).hom := by
  change Flat (W.ι ≫ Q.X.hom)
  infer_instance

instance : LocallyOfFinitePresentation (openOver Q W).hom := by
  change LocallyOfFinitePresentation (W.ι ≫ Q.X.hom)
  infer_instance

variable (j : J ⟶ K)
  (hW : ∀ {T : Over S} (x : T ⟶ Q.X) (g : T ⟶ K.X), Set.range x.left ⊆ W →
    (Set.range (g • x).left ⊆ W ↔ Set.range g.left ⊆ Set.range j.hom.hom.left))

include hW in
lemma range_smul_subset {Z : Over S} (g : Z ⟶ J.X) (x : Z ⟶ openOver Q W) :
    Set.range ((g ≫ j.hom.hom) • (x ≫ openι Q W)).left ⊆ W := by
  refine (hW _ _ (range_comp_openι_subset Q W x)).mpr ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨g.left z, rfl⟩

variable [IsOpenImmersion j.hom.hom.left]

/-- The action of `J` on the points of `W`, through `j` and the action on `Q`. -/
def openAction : PresheafTorsor.Action J ((schemeYoneda S).obj (openOver Q W)) where
  act g x := ⟨openLift Q W _ (range_smul_subset Q W j hW g x.down)⟩
  one_act x := by
    apply congrArg ULift.up
    apply openι_cancel
    rw [openLift_openι, MonObj.one_comp, one_smul]
  mul_act g h x := by
    apply congrArg ULift.up
    apply openι_cancel
    rw [openLift_openι, openLift_openι, openLift_openι, MonObj.mul_comp, mul_smul]
  naturality t g x := by
    apply congrArg ULift.up
    apply openι_cancel
    change (t ≫ openLift Q W _ (range_smul_subset Q W j hW g x.down)) ≫ openι Q W =
      openLift Q W _ (range_smul_subset Q W j hW (t ≫ g) (t ≫ x.down)) ≫ openι Q W
    rw [Category.assoc, openLift_openι, openLift_openι, ModObj.comp_smul]
    simp only [Category.assoc]
  simplyTransitive x y := by
    obtain ⟨h, hh, hu⟩ := Q.simplyTransitive (x.down ≫ openι Q W) (y.down ≫ openι Q W)
    have hr : Set.range h.left ⊆ Set.range j.hom.hom.left := by
      refine (hW _ _ (range_comp_openι_subset Q W x.down)).mp ?_
      rw [hh]
      exact range_comp_openι_subset Q W y.down
    refine ⟨subgroupLift j h hr, ?_, ?_⟩
    · change ULift.up _ = y
      congr 1
      apply openι_cancel
      rw [openLift_openι, subgroupLift_comp, hh]
    · intro g hg
      apply subgroup_cancel j
      rw [subgroupLift_comp]
      apply hu
      have hg' := congrArg (fun z => z.down ≫ openι Q W) hg
      simpa only [openLift_openι] using hg'

/-- The open subscheme represents its own points. -/
def openRepresents :
    ((schemeYoneda S).obj (openOver Q W)).RepresentableBy (openOver Q W) where
  homEquiv := Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

lemma openOver_surjective (hsurj : Set.range (W.ι ≫ Q.X.hom) = Set.univ) :
    Surjective (openOver Q W).hom :=
  ⟨Set.range_eq_univ.mp hsurj⟩

variable [Surjective (openOver Q W).hom]

/-- The open subscheme `W` as a torsor under `J`. -/
def openTorsor : FppfTorsor J :=
  (openAction Q W j hW).realize (openRepresents Q W)

lemma openTorsor_smul {Z : Over S} (g : Z ⟶ J.X) (p : Z ⟶ (openTorsor Q W j hW).X) :
    g • p = openLift Q W _ (range_smul_subset Q W j hW g p) :=
  congrArg ULift.down ((openAction Q W j hW).realize_smul (openRepresents Q W) g p)

/-- The inclusion of the open subtorsor, equivariant along `j`. -/
def openAlong : Along j (openTorsor Q W j hW) Q where
  hom := openι Q W
  equivariant g p :=
    (congrArg (· ≫ openι Q W) (openTorsor_smul Q W j hW g p)).trans (openLift_openι Q W _ _)

lemma openAlong_hom : (openAlong Q W j hW).hom.left = W.ι := rfl

omit [Surjective (openOver Q W).hom] in
include hW in
/-- An open `W` meeting every fibre and stable exactly under the translations by the
open subgroup is the image of an open subtorsor. -/
theorem exists_openSubtorsor (hsurj : Set.range (W.ι ≫ Q.X.hom) = Set.univ) :
    ∃ P : FppfTorsor J, ∃ f : Along j P Q, IsOpenImmersion f.hom.left ∧
      Set.range f.hom.left = W := by
  have := openOver_surjective Q W hsurj
  refine ⟨openTorsor Q W j hW, openAlong Q W j hW, ?_, ?_⟩
  · exact inferInstanceAs (IsOpenImmersion W.ι)
  · exact Scheme.Opens.range_ι W

end Open

section Compare

variable {j : J ⟶ K} {Q : FppfTorsor K}

/-- A map of torsors along a monomorphism of groups is a monomorphism. -/
theorem Along.mono_hom [IsOpenImmersion j.hom.hom.left] {P : FppfTorsor J} (f : Along j P Q) :
    Mono f.hom := by
  constructor
  intro Z x y hxy
  obtain ⟨g, rfl, -⟩ := P.simplyTransitive x y
  have h1 : (g ≫ j.hom.hom) • (x ≫ f.hom) = x ≫ f.hom := by
    rw [← f.equivariant]
    exact hxy.symm
  have h2 : g ≫ j.hom.hom = 1 :=
    (Q.simplyTransitive (x ≫ f.hom) (x ≫ f.hom)).unique h1 (one_smul _ _)
  have h3 : g = 1 := subgroup_cancel j (by rw [h2, MonObj.one_comp])
  rw [h3, one_smul]

/-- If the image of one torsor map along `j` lies in the image of another which is an open
immersion, the first factors through the second by a morphism of torsors. -/
theorem Along.exists_hom_of_range_subset [IsOpenImmersion j.hom.hom.left] {P P' : FppfTorsor J}
    (f : Along j P Q) (f' : Along j P' Q) [IsOpenImmersion f'.hom.left]
    (h : Set.range f.hom.left ⊆ Set.range f'.hom.left) :
    ∃ e : P ⟶ P', e.iso.hom ≫ f'.hom = f.hom := by
  have : Mono f'.hom := f'.mono_hom
  let ψ : P.X ⟶ P'.X := Over.homMk (IsOpenImmersion.lift f'.hom.left f.hom.left h) (by
    rw [← Over.w f'.hom, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w f.hom])
  have hψ : ψ ≫ f'.hom = f.hom := by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _
  have heq {Z : Over S} (g : Z ⟶ J.X) (x : Z ⟶ P.X) : (g • x) ≫ ψ = g • (x ≫ ψ) := by
    apply (cancel_mono f'.hom).mp
    rw [Category.assoc, hψ, f.equivariant, f'.equivariant, Category.assoc, hψ]
  let a : PresheafTorsor.ActionMap P.pointsAction P'.pointsAction :=
    ⟨(schemeYoneda S).map ψ, fun g x => congrArg ULift.up (heq g x.down)⟩
  obtain ⟨e, he⟩ := (pointsMapEquiv P P').surjective a
  have he' : (schemeYoneda S).map e.iso.hom = (schemeYoneda S).map ψ :=
    congrArg PresheafTorsor.ActionMap.hom he
  refine ⟨e, ?_⟩
  rw [(schemeYoneda S).map_injective he', hψ]

end Compare

end Langlands.GroupScheme.FppfTorsor
