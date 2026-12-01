import Langlands.AlgebraicGeometry.AffineDeRhamRefinementPullback
import Langlands.AlgebraicGeometry.AffineCechFunctionBaseChange

/-! # Degree-two refinement: composition, chart independence and Chern uniqueness -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HomologicalComplex TopologicalSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  [Smooth f] [IsSeparated f]

/-- The pullback along the identity with the identity chart assignment is the
identity on degree-two classes. -/
theorem exteriorCechH2Pullback_id (U : Scheme.AffineOpenCover.{u} X) [Finite U.I₀]
    (x : H2 f U) :
    exteriorCechH2Pullback (𝟙 X) (Category.id_comp f) (id : U.I₀ → U.I₀) (fun _ => le_rfl) x =
      x := by
  have h : exteriorCechTotalPullback (𝟙 X) (Category.id_comp f) (id : U.I₀ → U.I₀)
      (fun _ => le_rfl) = 𝟙 _ := by
    unfold exteriorCechTotalPullback
    rw [exteriorCechBicomplexPullback_eq_id _ _ rfl rfl, HomologicalComplex₂.total.map_id]
  change ((exteriorCechTotalH2Iso f U).inv ≫ homologyMap (exteriorCechTotalPullback (𝟙 X)
    (Category.id_comp f) (id : U.I₀ → U.I₀) (fun _ => le_rfl)) 2 ≫
      (exteriorCechTotalH2Iso f U).hom) x = x
  rw [h, homologyMap_id, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- Refinement along the identity chart assignment is the identity. -/
theorem refinementH2_id (U : Scheme.AffineOpenCover.{u} X) [Finite U.I₀] (x : H2 f U) :
    refinementH2 f U U id (fun _ => le_rfl) x = x := by
  rw [refinementH2_eq_pullback]
  exact exteriorCechH2Pullback_id f U x

/-- Refinements compose with the composite chart assignment. -/
theorem refinementH2_comp (U V T : Scheme.AffineOpenCover.{u} X) [Finite U.I₀] [Finite V.I₀]
    [Finite T.I₀] (β : V.I₀ → U.I₀) (hβ : ∀ i, coverOpens V i ≤ coverOpens U (β i))
    (δ : T.I₀ → V.I₀) (hδ : ∀ i, coverOpens T i ≤ coverOpens V (δ i)) (x : H2 f U) :
    refinementH2 f V T δ hδ (refinementH2 f U V β hβ x) =
      refinementH2 f U T (β ∘ δ) (fun i => (hδ i).trans (hβ (δ i))) x := by
  rw [refinementH2_eq_pullback, refinementH2_eq_pullback, refinementH2_eq_pullback,
    exteriorCechH2Pullback_comp]
  exact exteriorCechH2Pullback_congr _ _ _ _ (Category.comp_id _) rfl x

/-- Refinement depends only on the chart assignment, not on the proof of
compatibility. -/
theorem refinementH2_congr (U V : Scheme.AffineOpenCover.{u} X) [Finite U.I₀] [Finite V.I₀]
    (β β' : V.I₀ → U.I₀) (hβ : ∀ i, coverOpens V i ≤ coverOpens U (β i))
    (hβ' : ∀ i, coverOpens V i ≤ coverOpens U (β' i)) (e : β = β') (x : H2 f U) :
    refinementH2 f U V β hβ x = refinementH2 f U V β' hβ' x := by
  subst e
  rfl

omit [Smooth f] in
private lemma interOpens_cover (U V : Scheme.AffineOpenCover.{u} X) :
    (⨆ a : U.I₀ × V.I₀, coverOpens U a.1 ⊓ coverOpens V a.2) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨(U.idx x, V.idx x), U.covers x, V.covers x⟩

omit [Smooth f] in
/-- Intersect two affine covers of a separated scheme chart by chart. -/
abbrev interAffineCover (U V : Scheme.AffineOpenCover.{u} X) : Scheme.AffineOpenCover.{u} X :=
  affineCoverOfOpens (fun a : U.I₀ × V.I₀ => coverOpens U a.1 ⊓ coverOpens V a.2)
    (fun a => Langlands.AlgebraicGeometry.Modules.CechResolution.isAffineOpen_inf f
      (isAffineOpen_opensRange (U.f a.1)) (isAffineOpen_opensRange (V.f a.2)))
    (interOpens_cover U V)

instance (U V : Scheme.AffineOpenCover.{u} X) [Finite U.I₀] [Finite V.I₀] :
    Finite (interAffineCover f U V).I₀ :=
  inferInstanceAs (Finite (U.I₀ × V.I₀))

omit [Smooth f] in
lemma coverOpens_interAffineCover (U V : Scheme.AffineOpenCover.{u} X) (a : U.I₀ × V.I₀) :
    coverOpens (interAffineCover f U V) a = coverOpens U a.1 ⊓ coverOpens V a.2 :=
  coverOpens_affineCoverOfOpens _ _ _ a

variable {κ : Type u} [Finite κ]
  (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ Langlands.Scheme.relativeDifferentials f)

include E in
/-- With a finite global frame of relative differentials, degree-two
refinement does not depend on the chart assignment. -/
theorem refinementH2_chart_independent (U V : Scheme.AffineOpenCover.{u} X) [Finite U.I₀]
    [Finite V.I₀] (β₁ β₂ : V.I₀ → U.I₀) (hβ₁ : ∀ i, coverOpens V i ≤ coverOpens U (β₁ i))
    (hβ₂ : ∀ i, coverOpens V i ≤ coverOpens U (β₂ i)) (x : H2 f U) :
    refinementH2 f U V β₁ hβ₁ x = refinementH2 f U V β₂ hβ₂ x := by
  let T := interAffineCover f U U
  have hfst : ∀ a : T.I₀, coverOpens T a ≤ coverOpens U a.1 := fun a => by
    rw [coverOpens_interAffineCover]
    exact inf_le_left
  have hsnd : ∀ a : T.I₀, coverOpens T a ≤ coverOpens U a.2 := fun a => by
    rw [coverOpens_interAffineCover]
    exact inf_le_right
  let δ : U.I₀ → T.I₀ := fun i => (i, i)
  have hδ : ∀ i, coverOpens U i ≤ coverOpens T (δ i) := fun i => by
    rw [coverOpens_interAffineCover, inf_idem]
  have hinj := (refinementH2_bijective f T U δ hδ E).1
  have hT : refinementH2 f U T Prod.fst hfst x = refinementH2 f U T Prod.snd hsnd x := by
    apply hinj
    calc refinementH2 f T U δ hδ (refinementH2 f U T Prod.fst hfst x)
        = refinementH2 f U U (Prod.fst ∘ δ) (fun i => (hδ i).trans (hfst (δ i))) x :=
          refinementH2_comp f U T U Prod.fst hfst δ hδ x
      _ = refinementH2 f U U id (fun _ => le_rfl) x := refinementH2_congr f U U _ _ _ _ rfl x
      _ = x := refinementH2_id f U x
      _ = refinementH2 f U U id (fun _ => le_rfl) x := (refinementH2_id f U x).symm
      _ = refinementH2 f U U (Prod.snd ∘ δ) (fun i => (hδ i).trans (hsnd (δ i))) x :=
          refinementH2_congr f U U _ _ _ _ rfl x
      _ = refinementH2 f T U δ hδ (refinementH2 f U T Prod.snd hsnd x) :=
          (refinementH2_comp f U T U Prod.snd hsnd δ hδ x).symm
  let γ : V.I₀ → T.I₀ := fun k => (β₁ k, β₂ k)
  have hγ : ∀ k, coverOpens V k ≤ coverOpens T (γ k) := fun k => by
    rw [coverOpens_interAffineCover]
    exact le_inf (hβ₁ k) (hβ₂ k)
  calc refinementH2 f U V β₁ hβ₁ x
      = refinementH2 f U V (Prod.fst ∘ γ) (fun i => (hγ i).trans (hfst (γ i))) x :=
        refinementH2_congr f U V _ _ _ _ rfl x
    _ = refinementH2 f T V γ hγ (refinementH2 f U T Prod.fst hfst x) :=
        (refinementH2_comp f U T V Prod.fst hfst γ hγ x).symm
    _ = refinementH2 f T V γ hγ (refinementH2 f U T Prod.snd hsnd x) :=
        congrArg (refinementH2 f T V γ hγ) hT
    _ = refinementH2 f U V (Prod.snd ∘ γ) (fun i => (hγ i).trans (hsnd (γ i))) x :=
        refinementH2_comp f U T V Prod.snd hsnd γ hγ x
    _ = refinementH2 f U V β₂ hβ₂ x := refinementH2_congr f U V _ _ _ _ rfl x

include E in
/-- With a finite global frame of relative differentials, two degree-two
classes whose refinements to trivializing covers are first Chern classes of
the same line bundle are equal. -/
theorem eq_of_refinementH2_eq_firstChernClass (W : Scheme.AffineOpenCover.{u} X) [Finite W.I₀]
    (L : LineBundle X) (a b : H2 f W)
    (V₁ : Scheme.AffineOpenCover.{u} X) [Finite V₁.I₀] (ρ₁ : V₁.I₀ → W.I₀)
    (hρ₁ : ∀ k, coverOpens V₁ k ≤ coverOpens W (ρ₁ k)) (e₁ : CoverTrivialization V₁ L)
    (V₂ : Scheme.AffineOpenCover.{u} X) [Finite V₂.I₀] (ρ₂ : V₂.I₀ → W.I₀)
    (hρ₂ : ∀ k, coverOpens V₂ k ≤ coverOpens W (ρ₂ k)) (e₂ : CoverTrivialization V₂ L)
    (ha : refinementH2 f W V₁ ρ₁ hρ₁ a = firstChernClass f V₁ L e₁)
    (hb : refinementH2 f W V₂ ρ₂ hρ₂ b = firstChernClass f V₂ L e₂) : a = b := by
  let T := interAffineCover f V₁ V₂
  have hfst : ∀ k : T.I₀, coverOpens T k ≤ coverOpens V₁ k.1 := fun k => by
    rw [coverOpens_interAffineCover]
    exact inf_le_left
  have hsnd : ∀ k : T.I₀, coverOpens T k ≤ coverOpens V₂ k.2 := fun k => by
    rw [coverOpens_interAffineCover]
    exact inf_le_right
  let e : CoverTrivialization T L := CoverTrivialization.refine V₁ T Prod.fst hfst e₁
  have h₁ : refinementH2 f W T (ρ₁ ∘ Prod.fst) (fun k => (hfst k).trans (hρ₁ k.1)) a =
      firstChernClass f T L e :=
    (refinementH2_comp f W V₁ T ρ₁ hρ₁ Prod.fst hfst a).symm.trans
      ((congrArg (refinementH2 f V₁ T Prod.fst hfst) ha).trans
        (refinementH2_firstChernClass f V₁ T Prod.fst hfst e₁ e))
  have h₂ : refinementH2 f W T (ρ₂ ∘ Prod.snd) (fun k => (hsnd k).trans (hρ₂ k.2)) b =
      firstChernClass f T L e :=
    (refinementH2_comp f W V₂ T ρ₂ hρ₂ Prod.snd hsnd b).symm.trans
      ((congrArg (refinementH2 f V₂ T Prod.snd hsnd) hb).trans
        (refinementH2_firstChernClass f V₂ T Prod.snd hsnd e₂ e))
  apply (refinementH2_bijective f W T (ρ₁ ∘ Prod.fst) (fun k => (hfst k).trans (hρ₁ k.1)) E).1
  exact h₁.trans (h₂.symm.trans (refinementH2_chart_independent f E W T _ _ _ _ b))

/-- A degree-two class refines, on some finite trivializing refinement, to the
first Chern class of the line bundle. -/
def RefinesToFirstChern (W : Scheme.AffineOpenCover.{u} X)
    [Finite W.I₀] (L : LineBundle X) (c : H2 f W) : Prop :=
  ∃ (V₁ : Scheme.AffineOpenCover.{u} X) (_ : Finite V₁.I₀) (ρ : V₁.I₀ → W.I₀)
    (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens W (ρ k)) (e : CoverTrivialization V₁ L),
    refinementH2 f W V₁ ρ hρ c = firstChernClass f V₁ L e

include E in
/-- With a finite global frame of relative differentials, at most one class
refines to the first Chern class of a given line bundle. -/
theorem RefinesToFirstChern.unique (W : Scheme.AffineOpenCover.{u} X) [Finite W.I₀]
    (L : LineBundle X) {a b : H2 f W} (ha : RefinesToFirstChern f W L a)
    (hb : RefinesToFirstChern f W L b) : a = b := by
  obtain ⟨V₁, hV₁, ρ₁, hρ₁, e₁, he₁⟩ := ha
  obtain ⟨V₂, hV₂, ρ₂, hρ₂, e₂, he₂⟩ := hb
  exact eq_of_refinementH2_eq_firstChernClass f E W L a b V₁ ρ₁ hρ₁ e₁ V₂ ρ₂ hρ₂ e₂ he₁ he₂

include E in
/-- With a finite global frame of relative differentials, refining a class
that refines to a first Chern class gives a class with the same property. -/
theorem RefinesToFirstChern.refine (W₀ W : Scheme.AffineOpenCover.{u} X) [Finite W₀.I₀]
    [Finite W.I₀] (L : LineBundle X) (β : W.I₀ → W₀.I₀)
    (hβ : ∀ i, coverOpens W i ≤ coverOpens W₀ (β i)) {c : H2 f W₀}
    (hc : RefinesToFirstChern f W₀ L c) :
    RefinesToFirstChern f W L (refinementH2 f W₀ W β hβ c) := by
  obtain ⟨V₁, hV₁, ρ, hρ, e, he⟩ := hc
  let T := interAffineCover f V₁ W
  have hfst : ∀ k : T.I₀, coverOpens T k ≤ coverOpens V₁ k.1 := fun k => by
    rw [coverOpens_interAffineCover]
    exact inf_le_left
  have hsnd : ∀ k : T.I₀, coverOpens T k ≤ coverOpens W k.2 := fun k => by
    rw [coverOpens_interAffineCover]
    exact inf_le_right
  let e' : CoverTrivialization T L := CoverTrivialization.refine V₁ T Prod.fst hfst e
  refine ⟨T, inferInstance, Prod.snd, hsnd, e', ?_⟩
  calc refinementH2 f W T Prod.snd hsnd (refinementH2 f W₀ W β hβ c)
      = refinementH2 f W₀ T (β ∘ Prod.snd) (fun k => (hsnd k).trans (hβ k.2)) c :=
        refinementH2_comp f W₀ W T β hβ Prod.snd hsnd c
    _ = refinementH2 f W₀ T (ρ ∘ Prod.fst) (fun k => (hfst k).trans (hρ k.1)) c :=
        refinementH2_chart_independent f E W₀ T _ _ _ _ c
    _ = refinementH2 f V₁ T Prod.fst hfst (refinementH2 f W₀ V₁ ρ hρ c) :=
        (refinementH2_comp f W₀ V₁ T ρ hρ Prod.fst hfst c).symm
    _ = refinementH2 f V₁ T Prod.fst hfst (firstChernClass f V₁ L e) := by rw [he]
    _ = firstChernClass f T L e' := refinementH2_firstChernClass f V₁ T Prod.fst hfst e e'

end Langlands.AlgebraicGeometry.AffineCechDeRham
