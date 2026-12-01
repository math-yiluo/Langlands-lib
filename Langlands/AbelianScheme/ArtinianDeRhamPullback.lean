import Langlands.AbelianScheme.ArtinianDeRhamCompatiblePullback
import Langlands.AbelianScheme.ArtinianHodgeMorphismLifting
import Langlands.AlgebraicGeometry.AffineCechDeRhamCompatibleCovers

/-! # Corrected degree-one pullback on arbitrary finite affine covers -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B C : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]
  (a : quotientBaseChange I A ⟶ quotientBaseChange I B)

private abbrev CoverOfMap :=
  ReducedChartRefinement A.X.hom I (hom a ≫ quotientReductionMap B.X.hom I) U V

private def chooseCover : CoverOfMap U V a := by
  let : CompactSpace A.X.left := QuasiCompact.compactSpace_of_compactSpace A.X.hom
  exact Classical.choice (nonempty_reducedChartRefinement A.X.hom I hI _ U V)

private abbrev mapCharts (E : CoverOfMap U V a) : CompatibleDeRhamCharts a E.cover V :=
  ⟨E.targetIndex, E.targetLE⟩

private abbrev sourceRefinement (E : CoverOfMap U V a) :
    CompatibleDeRhamCharts (𝟙 (quotientBaseChange I A)) E.cover U :=
  CompatibleDeRhamCharts.ofRefinement E.sourceIndex E.sourceLE

private abbrev sourceEquiv (E : CoverOfMap U V a) : H1 A.X.hom U ≃ₗ[R] H1 A.X.hom E.cover :=
  LinearEquiv.ofBijective ((sourceRefinement U V a E).pullbackH1 hI)
    (CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective hI E.sourceIndex E.sourceLE)

/-- Pullback along an actual reduced abelian homomorphism, expressed in the
degree-one modules of the supplied finite affine covers. -/
def deRhamPullbackH1 : H1 B.X.hom V →ₗ[R] H1 A.X.hom U :=
  let E := chooseCover hI U V a
  (sourceEquiv hI U V a E).symm.toLinearMap.comp ((mapCharts U V a E).pullbackH1 hI)

private lemma compare_refinements (E F : CoverOfMap U V a)
    (p : H1 B.X.hom V →ₗ[R] H1 A.X.hom U)
    (hp : ((sourceRefinement U V a E).pullbackH1 hI).comp p = (mapCharts U V a E).pullbackH1 hI) :
    ((sourceRefinement U V a F).pullbackH1 hI).comp p = (mapCharts U V a F).pullbackH1 hI := by
  let T := intersectionAffineCover A E.cover F.cover
  have h₁ (i : T.I₀) : coverOpens T i ≤ coverOpens E.cover i.1 := by
    rw [coverOpens_intersection]
    exact inf_le_left
  have h₂ (i : T.I₀) : coverOpens T i ≤ coverOpens F.cover i.2 := by
    rw [coverOpens_intersection]
    exact inf_le_right
  let c₁ := CompatibleDeRhamCharts.ofRefinement (I := I) (U := T) (V := E.cover) Prod.fst h₁
  let c₂ := CompatibleDeRhamCharts.ofRefinement (I := I) (U := T) (V := F.cover) Prod.snd h₂
  let s₁ := sourceRefinement U V a E
  let s₂ := sourceRefinement U V a F
  have hs : (c₁.pullbackH1 hI).comp (s₁.pullbackH1 hI) =
      (c₂.pullbackH1 hI).comp (s₂.pullbackH1 hI) := by
    rw [← c₁.pullbackH1_comp hI s₁, ← c₂.pullbackH1_comp hI s₂]
    exact CompatibleDeRhamCharts.pullbackH1_eq hI _ _
  let m₁ := mapCharts U V a E
  let m₂ := mapCharts U V a F
  have hm : (c₁.pullbackH1 hI).comp (m₁.pullbackH1 hI) =
      (c₂.pullbackH1 hI).comp (m₂.pullbackH1 hI) := by
    rw [← c₁.pullbackH1_comp hI m₁, ← c₂.pullbackH1_comp hI m₂]
    exact CompatibleDeRhamCharts.pullbackH1_eq hI _ _
  apply LinearMap.ext
  intro x
  apply (CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (U := T) (V := F.cover)
    hI Prod.snd h₂).1
  change ((c₂.pullbackH1 hI).comp ((s₂.pullbackH1 hI).comp p)) x =
    ((c₂.pullbackH1 hI).comp (m₂.pullbackH1 hI)) x
  rw [← LinearMap.comp_assoc, ← hs, LinearMap.comp_assoc, hp, hm]

/-- Compute the pullback after any finite affine refinement of the source
that is compatible with the reduced morphism. -/
theorem deRhamPullbackH1_on_refinement (E : CoverOfMap U V a) :
    ((sourceRefinement U V a E).pullbackH1 hI).comp (deRhamPullbackH1 hI U V a) =
      (mapCharts U V a E).pullbackH1 hI := by
  apply compare_refinements hI U V a (chooseCover hI U V a) E
  apply LinearMap.ext
  intro x
  let F := chooseCover hI U V a
  change sourceEquiv hI U V a F ((sourceEquiv hI U V a F).symm
    ((mapCharts U V a F).pullbackH1 hI x)) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- With compatible charts on the supplied covers, the arbitrary-cover
pullback is the corrected Čech pullback on those covers. -/
theorem deRhamPullbackH1_eq_of_compatible (E : CompatibleDeRhamCharts a U V) :
    deRhamPullbackH1 hI U V a = E.pullbackH1 hI := by
  let F : CoverOfMap U V a :=
    { cover := U
      sourceIndex := id
      sourceLE := fun _ => le_rfl
      targetIndex := E.index
      targetLE := E.le_preimage }
  have h := deRhamPullbackH1_on_refinement hI U V a F
  change ((CompatibleDeRhamCharts.ofRefinement (I := I) (U := U) (V := U)
    id (fun _ => le_rfl)).pullbackH1 hI).comp (deRhamPullbackH1 hI U V a) = E.pullbackH1 hI at h
  rwa [CompatibleDeRhamCharts.pullbackH1_identity, LinearMap.id_comp] at h

/-- Pullback class maps on the fixed cover send the identity to the identity. -/
theorem deRhamPullbackH1_id :
    deRhamPullbackH1 hI U U (𝟙 (quotientBaseChange I A)) = LinearMap.id :=
  (deRhamPullbackH1_eq_of_compatible hI U U _ (CompatibleDeRhamCharts.ofRefinement id
    (fun _ => le_rfl))).trans (CompatibleDeRhamCharts.pullbackH1_identity hI)

/-- Target affine refinement commutes with corrected pullback. -/
theorem deRhamPullbackH1_refine_target {T : Scheme.AffineOpenCover.{u} B.X.left}
    [Finite T.I₀] (α : T.I₀ → V.I₀) (hα : ∀ i, coverOpens T i ≤ coverOpens V (α i)) :
    (deRhamPullbackH1 hI U T a).comp
        ((CompatibleDeRhamCharts.ofRefinement (I := I) α hα).pullbackH1 hI) =
      deRhamPullbackH1 hI U V a := by
  let E := chooseCover hI U T a
  let D := CompatibleDeRhamCharts.ofRefinement (I := I) α hα
  let F : CoverOfMap U V a :=
    { cover := E.cover
      sourceIndex := E.sourceIndex
      sourceLE := E.sourceLE
      targetIndex := α ∘ E.targetIndex
      targetLE := by
        intro i
        exact (E.targetLE i).trans ((hom a ≫ quotientReductionMap B.X.hom I).preimage_mono
          (hα (E.targetIndex i))) }
  let r := sourceRefinement U T a E
  have hE := deRhamPullbackH1_on_refinement hI U T a E
  have hF := deRhamPullbackH1_on_refinement hI U V a F
  have hc : ((mapCharts U T a E).comp D).pullbackH1 hI = (mapCharts U V a F).pullbackH1 hI := by
    have aux (m : quotientBaseChange I A ⟶ quotientBaseChange I B) (hm : m = a)
        (G : CompatibleDeRhamCharts m E.cover V) :
        G.pullbackH1 hI = (mapCharts U V a F).pullbackH1 hI := by
      subst m
      exact G.pullbackH1_eq hI _
    exact aux _ (Category.comp_id a) _
  apply LinearMap.ext
  intro x
  apply (sourceEquiv hI U T a E).injective
  change (((r.pullbackH1 hI).comp ((deRhamPullbackH1 hI U T a).comp (D.pullbackH1 hI))) x) =
    (((r.pullbackH1 hI).comp (deRhamPullbackH1 hI U V a)) x)
  change ((r.pullbackH1 hI).comp (deRhamPullbackH1 hI U T a)) = _ at hE
  change ((r.pullbackH1 hI).comp (deRhamPullbackH1 hI U V a)) = _ at hF
  rw [← LinearMap.comp_assoc, hE, hF, ← CompatibleDeRhamCharts.pullbackH1_comp, hc]

/-- A reduced abelian homomorphism lifts if pullback preserves the Hodge
step on the supplied finite affine covers. -/
theorem exists_lift_of_deRhamPullbackH1_preserves
    (h : ∀ z ∈ hodgeF1 B.X.hom V, deRhamPullbackH1 hI U V a z ∈ hodgeF1 A.X.hom U) :
    ∃ f : A ⟶ B, (baseChange (quotientBaseMap I)).map f = a := by
  let E := chooseCover hI U V a
  apply exists_hom_lift_of_hodge_preservation_local A B I hI a E.targetIndex E.targetLE
  intro z hz
  have hE := LinearMap.congr_fun (deRhamPullbackH1_on_refinement hI U V a E) z
  change (mapCharts U V a E).pullbackH1 hI z ∈ hodgeF1 A.X.hom E.cover
  rw [← hE, LinearMap.comp_apply]
  change (CompatibleDeRhamCharts.ofRefinement (I := I) (U := E.cover) (V := U)
    E.sourceIndex E.sourceLE).pullbackH1 hI (deRhamPullbackH1 hI U V a z) ∈ hodgeF1 A.X.hom E.cover
  rw [CompatibleDeRhamCharts.pullbackH1_ofRefinement]
  exact schemePullbackH1_maps_hodgeF1 _ _ _ _ (h z hz)

variable (W : Scheme.AffineOpenCover.{u} C.X.left) [Finite W.I₀]
  (b : quotientBaseChange I B ⟶ quotientBaseChange I C)

/-- On arbitrary finite affine covers, the corrected pullbacks compose
contravariantly. -/
theorem deRhamPullbackH1_comp :
    deRhamPullbackH1 hI U W (a ≫ b) =
      (deRhamPullbackH1 hI U V a).comp (deRhamPullbackH1 hI V W b) := by
  let F := chooseCover hI V W b
  let E := chooseCover hI U F.cover a
  let c := mapCharts U F.cover a E
  let d := mapCharts V W b F
  let T : CoverOfMap U W (a ≫ b) :=
    { cover := E.cover
      sourceIndex := E.sourceIndex
      sourceLE := E.sourceLE
      targetIndex := (c.comp d).index
      targetLE := (c.comp d).le_preimage }
  let r := sourceRefinement U F.cover a E
  let s := sourceRefinement V W b F
  have hc := deRhamPullbackH1_on_refinement hI U F.cover a E
  have hd := deRhamPullbackH1_on_refinement hI V W b F
  have ht := deRhamPullbackH1_on_refinement hI U W (a ≫ b) T
  have h := deRhamPullbackH1_refine_target hI U V a F.sourceIndex F.sourceLE
  change (r.pullbackH1 hI).comp (deRhamPullbackH1 hI U F.cover a) = c.pullbackH1 hI at hc
  change (s.pullbackH1 hI).comp (deRhamPullbackH1 hI V W b) = d.pullbackH1 hI at hd
  change (r.pullbackH1 hI).comp (deRhamPullbackH1 hI U W (a ≫ b)) = (c.comp d).pullbackH1 hI at ht
  change (deRhamPullbackH1 hI U F.cover a).comp (s.pullbackH1 hI) = deRhamPullbackH1 hI U V a at h
  apply LinearMap.ext
  intro x
  apply (sourceEquiv hI U F.cover a E).injective
  change ((r.pullbackH1 hI).comp (deRhamPullbackH1 hI U W (a ≫ b))) x =
    ((r.pullbackH1 hI).comp ((deRhamPullbackH1 hI U V a).comp (deRhamPullbackH1 hI V W b))) x
  rw [ht, CompatibleDeRhamCharts.pullbackH1_comp]
  let z := deRhamPullbackH1 hI V W b x
  let p := deRhamPullbackH1 hI U F.cover a
  calc
    _ = r.pullbackH1 hI (p (d.pullbackH1 hI x)) :=
      (LinearMap.congr_fun hc (d.pullbackH1 hI x)).symm
    _ = r.pullbackH1 hI (p (s.pullbackH1 hI z)) :=
      congrArg (fun y => r.pullbackH1 hI (p y)) (LinearMap.congr_fun hd x).symm
    _ = _ := congrArg (r.pullbackH1 hI) (LinearMap.congr_fun h z)

end Langlands.AbelianScheme
