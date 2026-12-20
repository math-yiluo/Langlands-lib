import Langlands.Ngo.Hitchin.TwistedWeylTorsor

/-! # Simple transitivity on the twisted toral cover: proof

Two lifts of a parameter on a test scheme are compared in every line frame of
`D`, where the twisted cover, the twisted regular open and the twisted Weyl
action become the untwisted ones. The resulting local sections of the Weyl
group are unique, so they agree on overlaps and glue on the open cover of the
test scheme by the chosen trivializing neighbourhoods of `D`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u v w z

namespace Langlands.Ngo.Hitchin

namespace FramedDescent

variable {Y : Scheme.{u}}

/-- An open subscheme of a test scheme, as a scheme over the base. -/
abbrev testOpen (Z : Over Y) (U : Z.left.Opens) : Over Y := Over.mk (U.ι ≫ Z.hom)

/-- The inclusion of an open subscheme into the test scheme. -/
def incl (Z : Over Y) (U : Z.left.Opens) : testOpen Z U ⟶ Z := Over.homMk U.ι rfl

/-- Morphisms over the base that agree on the members of an open cover of the
source are equal. -/
theorem hom_ext {Z G : Over Y} {ι : Type*} (U : ι → Z.left.Opens)
    (hU : TopologicalSpace.IsOpenCover U) {x y : Z ⟶ G}
    (h : ∀ i, incl Z (U i) ≫ x = incl Z (U i) ≫ y) : x = y := by
  ext1
  exact Scheme.Cover.hom_ext (Z.left.openCoverOfIsOpenCover U hU) _ _
    fun i => congrArg CommaMorphism.left (h i)

variable (D : LineBundle Y) (Z : Over Y)

/-- The preimage in a test scheme of the chosen trivializing neighbourhood of `D`
around the image of a point. -/
def frameOpen (r : Z.left) : Z.left.Opens := Z.hom ⁻¹ᵁ D.trivializingOpen (Z.hom r)

theorem mem_frameOpen (r : Z.left) : r ∈ frameOpen D Z r := D.mem_trivializingOpen _

theorem isOpenCover_frameOpen : TopologicalSpace.IsOpenCover (frameOpen D Z) :=
  eq_top_iff.mpr fun r _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨r, mem_frameOpen D Z r⟩

/-- The frame of `D` on each of these opens. -/
def frame (r : Z.left) : LineFrame D (testOpen Z (frameOpen D Z r)) :=
  (localFrame D (Z.hom r)).restrict
    (Over.homMk (Z.hom ∣_ D.trivializingOpen (Z.hom r)) (morphismRestrict_ι Z.hom _))

variable {D Z}

/-- If on every test with a frame of `D` exactly one section of `H` carries the
restriction of `t` to the restriction of `t'`, then exactly one section of `H`
over the whole test carries `t` to `t'`. -/
theorem existsUnique_act {H : GroupScheme Y} {T : Over Y} (α : SchemeAction H T)
    (t t' : Z ⟶ T)
    (h : ∀ {U : Over Y} (f : U ⟶ Z), LineFrame D U →
      ∃! g : U ⟶ H.X, α.act g (f ≫ t) = f ≫ t') :
    ∃! g : Z ⟶ H.X, α.act g t = t' := by
  let U := frameOpen D Z
  have hU : TopologicalSpace.IsOpenCover U := isOpenCover_frameOpen D Z
  have uniq (g₁ g₂ : Z ⟶ H.X) (h₁ : α.act g₁ t = t') (h₂ : α.act g₂ t = t') : g₁ = g₂ := by
    apply hom_ext U hU
    intro i
    apply (h (incl Z (U i)) (frame D Z i)).unique
    · rw [← SchemeAction.naturality, h₁]
    · rw [← SchemeAction.naturality, h₂]
  choose g hg using fun i => (h (incl Z (U i)) (frame D Z i)).exists
  have compat (i j : Z.left) : pullback.fst (U i).ι (U j).ι ≫ (g i).left =
      pullback.snd (U i).ι (U j).ι ≫ (g j).left := by
    let P : Over Y := Over.mk (pullback.fst (U i).ι (U j).ι ≫ (U i).ι ≫ Z.hom)
    let a : P ⟶ testOpen Z (U i) := Over.homMk (pullback.fst _ _) rfl
    let b : P ⟶ testOpen Z (U j) := Over.homMk (pullback.snd _ _) (by
      change pullback.snd _ _ ≫ (U j).ι ≫ Z.hom = pullback.fst _ _ ≫ (U i).ι ≫ Z.hom
      rw [pullback.condition_assoc])
    have hab : a ≫ incl Z (U i) = b ≫ incl Z (U j) := by
      ext1
      exact pullback.condition
    have he := (h (a ≫ incl Z (U i)) ((frame D Z i).restrict a)).unique
      (y₁ := a ≫ g i) (y₂ := b ≫ g j) (by
        simp only [Category.assoc]
        rw [← SchemeAction.naturality, hg]) (by
        rw [hab]
        simp only [Category.assoc]
        rw [← SchemeAction.naturality, hg])
    exact congrArg CommaMorphism.left he
  let 𝒰 := Z.left.openCoverOfIsOpenCover U hU
  let gl : Z.left ⟶ H.X.left := 𝒰.glueMorphisms (fun i => (g i).left) compat
  have hgl (i : Z.left) : (U i).ι ≫ gl = (g i).left := 𝒰.ι_glueMorphisms _ compat i
  let G : Z ⟶ H.X := Over.homMk gl (by
    apply Scheme.Cover.hom_ext 𝒰
    intro i
    change (U i).ι ≫ gl ≫ H.X.hom = (U i).ι ≫ Z.hom
    rw [reassoc_of% (hgl i)]
    exact Over.w (g i))
  have hG (i : Z.left) : incl Z (U i) ≫ G = g i := by
    ext1
    exact hgl i
  have hact : α.act G t = t' := by
    apply hom_ext U hU
    intro i
    rw [SchemeAction.naturality, hG, hg]
  exact ⟨G, hact, fun g' hg' => uniq g' G hg' hact⟩

end FramedDescent

open FramedDescent

/-- Ngô §§5.3–5.4: simple transitivity of the outer Weyl group on regular toral
lifts passes to the toral cover twisted by a line bundle. -/
theorem twistedWeylTorsor : TwistedWeylTorsorStatement.{u, v, w, z} := by
  intro B X Θ _ ρ k _ M _ I _ N _ R f a A d E D W hW Z t t' hcov hreg
  apply existsUnique_act (D := D) (W.twistedAction E D) t t'
  intro U g e
  -- coordinates in the frame `e`
  have hchart (x : U ⟶ E.twistedSpace D) :
      (scalarTwist (Hitchin.Dilation.ofGm E.baseAction) D).chart e (x ≫ E.twistedCover D) =
        (scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D).chart e x ≫ A.cover :=
    Hitchin.Dilation.Equivariant.map_chart E.cover_equivariant _ _ e x
  have hiff (w : U ⟶ W.group.X) :
      (W.twistedAction E D).act w (g ≫ t) = g ≫ t' ↔
        W.action.act w ((scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D).chart e (g ≫ t)) =
          (scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D).chart e (g ≫ t') := by
    have hw := W.twistedAction_chart E D e w (g ≫ t)
    simp only at hw
    rw [← hw]
    exact ((scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D).chart e).injective.eq_iff.symm
  have hc : (scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D).chart e (g ≫ t) ≫ A.cover =
      (scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D).chart e (g ≫ t') ≫ A.cover := by
    rw [← hchart, ← hchart, Category.assoc, Category.assoc, hcov]
  have hr : ((scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D).chart e (g ≫ t) ≫
      A.cover).left ⁻¹ᵁ A.regular = ⊤ := by
    rw [← hchart, ← E.preimage_twistedRegular e]
    refine eq_top_iff.mpr fun x _ => ?_
    have hx := hreg ⟨g.left x, rfl⟩
    exact hx
  obtain ⟨w, hw, hu⟩ := hW _ _ hr hc
  exact ⟨w, (hiff w).2 hw, fun w' hw' => hu w' ((hiff w').1 hw')⟩

end Langlands.Ngo.Hitchin
