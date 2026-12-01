import Langlands.AbelianScheme.ArtinianDeRhamRefinement
import Langlands.AlgebraicGeometry.AffineCechFunctionBaseChange
import Langlands.AlgebraicGeometry.AffineCechDeRhamGlobalComparison
import Langlands.AlgebraicGeometry.AffineCechDeRhamReducedComposition

/-! # Independence of the chart assignment for degree-one de Rham pullback -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.AffineCechDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (B : AbelianScheme (Spec (CommRingCat.of R)))
  (U V : Scheme.AffineOpenCover.{u} B.X.left) [Finite U.I₀] [Finite V.I₀]
  (I : Ideal R) (hI : I * I = ⊥)

local notation "q" => quotientReductionMap B.X.hom I
local notation "Q" => quotientReduction B.X.hom I

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [Finite U.I₀] [Finite V.I₀] in
include hI in
private lemma thickRefinement {α : U.I₀ → V.I₀}
    (hα : ∀ i, q ⁻¹ᵁ coverOpens U i ≤ (𝟙 Q ≫ q) ⁻¹ᵁ coverOpens V (α i))
    (i : U.I₀) : coverOpens U i ≤ (𝟙 B.X.left) ⁻¹ᵁ coverOpens V (α i) := by
  let : Surjective q := quotientReductionMap_surjective B.X.hom I hI
  rw [Scheme.Hom.id_preimage]
  intro x hx
  obtain ⟨y, rfl⟩ := (q).surjective x
  have h := hα i (show y ∈ q ⁻¹ᵁ coverOpens U i from hx)
  simpa only [Category.id_comp, Scheme.Hom.mem_preimage] using h

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
/-- A refinement on the reduction lifts to the identity on the scheme and
computes the ordinary refinement on degree-one cohomology. -/
lemma reducedRefinement_eq {α : U.I₀ → V.I₀}
    (hα : ∀ i, q ⁻¹ᵁ coverOpens U i ≤ (𝟙 Q ≫ q) ⁻¹ᵁ coverOpens V (α i)) :
    reducedSchemePullbackH1 (U := U) (V := V) I hI (𝟙 Q) (Category.id_comp _) α hα =
      schemePullbackH1 (𝟙 B.X.left) (Category.id_comp B.X.hom) α
        (thickRefinement B U V I hI hα) :=
  reductionPullbackH1_eq_schemePullbackH1 I hI (𝟙 B.X.left) (Category.id_comp _) α
    (thickRefinement B U V I hI hα) (𝟙 Q ≫ q) _ ((Category.comp_id q).trans (Category.id_comp q).symm)

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [Finite U.I₀] [Finite V.I₀] in
private lemma intersectionOpens_cover :
    (⨆ a : U.I₀ × V.I₀, coverOpens U a.1 ⊓ coverOpens V a.2) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨(U.idx x, V.idx x), U.covers x, V.covers x⟩

/-- Intersect two finite affine covers chart by chart. -/
abbrev intersectionAffineCover : Scheme.AffineOpenCover.{u} B.X.left :=
  affineCoverOfOpens (fun a : U.I₀ × V.I₀ => coverOpens U a.1 ⊓ coverOpens V a.2)
    (fun a => Langlands.AlgebraicGeometry.Modules.CechResolution.isAffineOpen_inf B.X.hom
      (isAffineOpen_opensRange (U.f a.1)) (isAffineOpen_opensRange (V.f a.2)))
    (intersectionOpens_cover B U V)

instance : Finite (intersectionAffineCover B U V).I₀ :=
  inferInstanceAs (Finite (U.I₀ × V.I₀))

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [Finite U.I₀] [Finite V.I₀] in
lemma coverOpens_intersection (a : U.I₀ × V.I₀) :
    coverOpens (intersectionAffineCover B U V) a = coverOpens U a.1 ⊓ coverOpens V a.2 :=
  coverOpens_affineCoverOfOpens _ _ _ a

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private lemma reducedIdentity_eq_id (m : Q ⟶ Q)
    (hm : m ≫ pullback.snd B.X.hom (quotientBaseMap I) = pullback.snd B.X.hom (quotientBaseMap I))
    (h : m = 𝟙 Q) (α : U.I₀ → U.I₀) (hα : α = id)
    (e : ∀ i, q ⁻¹ᵁ coverOpens U i ≤ (m ≫ q) ⁻¹ᵁ coverOpens U (α i)) :
    reducedSchemePullbackH1 (U := U) (V := U) I hI m hm α e = LinearMap.id := by
  subst m
  exact reducedSchemePullbackH1_id I hI α hα e

private lemma reducedIntersectionRefinement_eq :
    let W := intersectionAffineCover B V V
    let h₁ (j : W.I₀) : q ⁻¹ᵁ coverOpens W j ≤ (𝟙 Q ≫ q) ⁻¹ᵁ coverOpens V j.1 := by
      rw [coverOpens_intersection, Category.id_comp]
      exact (q).preimage_mono inf_le_left
    let h₂ (j : W.I₀) : q ⁻¹ᵁ coverOpens W j ≤ (𝟙 Q ≫ q) ⁻¹ᵁ coverOpens V j.2 := by
      rw [coverOpens_intersection, Category.id_comp]
      exact (q).preimage_mono inf_le_right
    reducedSchemePullbackH1 (U := W) (V := V) I hI (𝟙 Q) (Category.id_comp _) Prod.fst h₁ =
      reducedSchemePullbackH1 (U := W) (V := V) I hI (𝟙 Q) (Category.id_comp _) Prod.snd h₂ := by
  dsimp only
  let W := intersectionAffineCover B V V
  let r := 𝟙 Q
  let hr : r ≫ pullback.snd B.X.hom (quotientBaseMap I) = pullback.snd B.X.hom (quotientBaseMap I) :=
    Category.id_comp _
  let δ : V.I₀ → W.I₀ := fun i => (i, i)
  have hδ (i : V.I₀) : q ⁻¹ᵁ coverOpens V i ≤ (r ≫ q) ⁻¹ᵁ coverOpens W (δ i) := by
    rw [coverOpens_intersection, inf_idem, Category.id_comp]
  let d := reducedSchemePullbackH1 (U := V) (V := W) I hI r hr δ hδ
  have hd : Function.Injective d := by
    rw [show d = _ from reducedRefinement_eq B V W I hI hδ]
    exact (deRhamRefinement_bijective B V W δ _).1
  have hcomp (a : W.I₀ → V.I₀) (ha : a ∘ δ = id)
      (e : ∀ j, q ⁻¹ᵁ coverOpens W j ≤ (r ≫ q) ⁻¹ᵁ coverOpens V (a j)) :
      d.comp (reducedSchemePullbackH1 (U := W) (V := V) I hI r hr a e) = LinearMap.id := by
    rw [← reducedSchemePullbackH1_comp (U := V) (V := W) (W := V) I hI r r hr hr δ a hδ e]
    exact reducedIdentity_eq_id B V I hI _ _ (Category.id_comp _) _ ha _
  apply LinearMap.ext
  intro x
  apply hd
  exact (LinearMap.congr_fun (hcomp Prod.fst rfl _) x).trans
    (LinearMap.congr_fun (hcomp Prod.snd rfl _) x).symm

section

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f]
  (S : Scheme.AffineOpenCover.{u} X) [Finite S.I₀]
  (m : quotientReduction f I ⟶ quotientReduction B.X.hom I)
  (hm : m ≫ pullback.snd B.X.hom (quotientBaseMap I) = pullback.snd f (quotientBaseMap I))

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private lemma reduced_morphism_congr (n : quotientReduction f I ⟶ Q)
    (hn : n ≫ pullback.snd B.X.hom (quotientBaseMap I) = pullback.snd f (quotientBaseMap I))
    (h : n = m) (α : S.I₀ → V.I₀)
    (e : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens S i ≤
      (n ≫ q) ⁻¹ᵁ coverOpens V (α i))
    (d : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens S i ≤
      (m ≫ q) ⁻¹ᵁ coverOpens V (α i)) :
    reducedSchemePullbackH1 (U := S) (V := V) I hI n hn α e =
    reducedSchemePullbackH1 (U := S) (V := V) I hI m hm α d := by
  subst n
  rfl

/-- The corrected pullback depends on the reduced morphism and the covers.
Choosing a different compatible index assignment gives the same linear map. -/
theorem reducedPullbackH1_eq_of_chartChoice
    (α β : S.I₀ → V.I₀)
    (hα : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens S i ≤
      (m ≫ q) ⁻¹ᵁ coverOpens V (α i))
    (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens S i ≤
      (m ≫ q) ⁻¹ᵁ coverOpens V (β i)) :
    reducedSchemePullbackH1 (U := S) (V := V) I hI m hm α hα =
    reducedSchemePullbackH1 (U := S) (V := V) I hI m hm β hβ := by
  let W := intersectionAffineCover B V V
  let γ : S.I₀ → W.I₀ := fun i => (α i, β i)
  have hγ (i : S.I₀) : quotientReductionMap f I ⁻¹ᵁ coverOpens S i ≤
      (m ≫ q) ⁻¹ᵁ coverOpens W (γ i) := by
    rw [coverOpens_intersection]
    exact fun x hx => ⟨hα i hx, hβ i hx⟩
  let P := reducedSchemePullbackH1 (U := S) (V := W) I hI m hm γ hγ
  have hcomp (a : W.I₀ → V.I₀) (e : ∀ j, q ⁻¹ᵁ coverOpens W j ≤
      (𝟙 Q ≫ q) ⁻¹ᵁ coverOpens V (a j))
      (d : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens S i ≤
        (m ≫ q) ⁻¹ᵁ coverOpens V ((a ∘ γ) i)) :
      reducedSchemePullbackH1 (U := S) (V := V) I hI m hm (a ∘ γ) d =
        P.comp (reducedSchemePullbackH1 (U := W) (V := V) I hI (𝟙 Q) (Category.id_comp _) a e) := by
    rw [← reducedSchemePullbackH1_comp (U := S) (V := W) (W := V) I hI m (𝟙 Q)
      hm (Category.id_comp _) γ a hγ e]
    exact (reduced_morphism_congr B V I hI f S m hm _ _ (Category.comp_id m) _ _ d).symm
  have h := reducedIntersectionRefinement_eq B V I hI
  change reducedSchemePullbackH1 (U := W) (V := V) I hI (𝟙 Q) (Category.id_comp _)
    Prod.fst _ = reducedSchemePullbackH1 (U := W) (V := V) I hI (𝟙 Q) (Category.id_comp _)
    Prod.snd _ at h
  exact (hcomp Prod.fst _ hα).trans ((congrArg (P.comp ·) h).trans (hcomp Prod.snd _ hβ).symm)

end

end Langlands.AbelianScheme
