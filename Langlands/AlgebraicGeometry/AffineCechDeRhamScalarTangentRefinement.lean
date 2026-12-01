import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarTangent
import Langlands.AlgebraicGeometry.AffineDeRhamRefinementH2

/-! # Refinement and the scalar tangent evaluation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open RelativeForms

namespace RelativeForms

variable {R k A A₁ B B₁ C : Type u} [CommRing R] [Field k] [Algebra R k]
  [CommRing A] [CommRing A₁] [CommRing B] [CommRing B₁] [CommRing C]
  [Algebra R A] [Algebra R A₁] [Algebra k B] [Algebra k B₁] [Algebra k C]

/-- Evaluation of scalar pullbacks of forms is unchanged by an algebra map on
the source compatible with the two dual-number points. -/
lemma epsilonEvaluation_mapOneAcross_mapOne (ψ : A →ₐ[R] A₁) (φ : A →+* B)
    (hφ : ∀ r : R, φ (algebraMap R A r) = algebraMap k B (algebraMap R k r))
    (φ₁ : A₁ →+* B₁) (hφ₁ : ∀ r : R, φ₁ (algebraMap R A₁ r) = algebraMap k B₁ (algebraMap R k r))
    (G : B →ₐ[k] DualNumber C) (G₁ : B₁ →ₐ[k] DualNumber C)
    (h : ∀ s, G₁ (φ₁ (ψ s)) = G (φ s)) (ω : Ω[A⁄R]) :
    epsilonEvaluation G₁ (mapOneAcross φ₁ hφ₁ (mapOne ψ ω)) =
      epsilonEvaluation G (mapOneAcross φ hφ ω) := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun ω _ =>
      epsilonEvaluation G₁ (mapOneAcross φ₁ hφ₁ (mapOne ψ ω)) =
        epsilonEvaluation G (mapOneAcross φ hφ ω)) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩
    rw [mapOne_d, mapOneAcross_d, mapOneAcross_d, epsilonEvaluation_D, epsilonEvaluation_D]
    exact congrArg TrivSqZeroExt.snd (h x)
  · rw [(mapOne ψ).map_zero, (mapOneAcross φ₁ hφ₁).map_zero, (mapOneAcross φ hφ).map_zero,
      (epsilonEvaluation G₁).map_zero, (epsilonEvaluation G).map_zero]
  · intro x y _ _ hx hy
    rw [(mapOne ψ).map_add, (mapOneAcross φ₁ hφ₁).map_add, (mapOneAcross φ hφ).map_add,
      (epsilonEvaluation G₁).map_add, (epsilonEvaluation G).map_add, hx, hy]
  · intro x η _ hη
    rw [(mapOne ψ).map_smulₛₗ, (mapOneAcross φ₁ hφ₁).map_smulₛₗ, (mapOneAcross φ hφ).map_smulₛₗ,
      epsilonEvaluation_smul, epsilonEvaluation_smul, hη]
    exact congrArg (· * _) (congrArg TrivSqZeroExt.fst (h x))

end RelativeForms

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ Spec (CommRingCat.of R)}
  (a : thickening f ⟶ Y) (ha : a ≫ g = projection f ≫ f ≫ scalarBaseMap (R := R) k)
  (U : Scheme.AffineOpenCover.{u} X) (V V₁ : Scheme.AffineOpenCover.{u} Y)
  (ρ : V₁.I₀ → V.I₀) (hρ : ∀ i, coverOpens V₁ i ≤ coverOpens V (ρ i))
  (α₁ : U.I₀ → V₁.I₀) (hα₁ : ∀ i, projection f ⁻¹ᵁ coverOpens U i ≤ a ⁻¹ᵁ coverOpens V₁ (α₁ i))

include hρ hα₁ in
lemma refine_chart_le (i : U.I₀) :
    projection f ⁻¹ᵁ coverOpens U i ≤ a ⁻¹ᵁ coverOpens V ((ρ ∘ α₁) i) :=
  (hα₁ i).trans (a.preimage_mono (hρ (α₁ i)))

/-- The scalar tangent evaluation of a refined one-form cochain, with a chart
assignment into the refinement, is the evaluation of the original cochain with
the composite chart assignment. -/
theorem scalarTangentCochainEvaluation_refine (p : ℕ) (b : Cochains V (oneForms g) p) :
    scalarTangentCochainEvaluation a ha U V₁ α₁ hα₁ p
        (((moduleCechRefinement V V₁ ρ hρ).app (oneForms g)).f p b) =
      scalarTangentCochainEvaluation a ha U V (ρ ∘ α₁) (refine_chart_le a U V V₁ ρ hρ α₁ hα₁) p b := by
  funext σ
  let O := inter (coverOpens V) ((ρ ∘ α₁) ∘ σ)
  let O₁ := inter (coverOpens V₁) (α₁ ∘ σ)
  let hle : O₁ ≤ O := inter_le_affineCoverRefinement V V₁ ρ hρ (α₁ ∘ σ)
  let h₁ := tangentTuple_le (scalarThickeningMap a ha) U (scalarAffineCover g k V₁) α₁
    (scalarThickening_le a ha U V₁ α₁ hα₁) σ
  let h := tangentTuple_le (scalarThickeningMap a ha) U (scalarAffineCover g k V) (ρ ∘ α₁)
    (scalarThickening_le a ha U V (ρ ∘ α₁) (refine_chart_le a U V V₁ ρ hρ α₁ hα₁)) σ
  let e₁ := (inter_scalarAffineCover g k V₁ (α₁ ∘ σ)).le
  let e := (inter_scalarAffineCover g k V ((ρ ∘ α₁) ∘ σ)).le
  let G₁ := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h₁
  let G := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h
  have hO : projection f ⁻¹ᵁ inter (coverOpens U) σ ≤ a ⁻¹ᵁ O := fun x hx => by
    have := h hx
    rw [← scalarThickeningMap_fst a ha]
    exact e this
  have hO₁ : projection f ⁻¹ᵁ inter (coverOpens U) σ ≤ a ⁻¹ᵁ O₁ := fun x hx => by
    have := h₁ hx
    rw [← scalarThickeningMap_fst a ha]
    exact e₁ this
  have hs : ∀ s : Γ(Y, O), G₁ (scalarSectionMap g k O₁ _ e₁
      (((sectionAlgebras g).map (homOfLE hle).op).hom s)) = G (scalarSectionMap g k O _ e s) := by
    intro s
    apply (sectionEquiv f (inter (coverOpens U) σ)).injective
    rw [sectionEquiv_tangentSectionMap_scalar a ha e₁ h₁ hO₁,
      sectionEquiv_tangentSectionMap_scalar a ha e h hO]
    change ((Y.presheaf.map (homOfLE hle).op) ≫ a.appLE O₁ _ hO₁).hom s = _
    rw [Scheme.Hom.map_appLE]
  exact epsilonEvaluation_mapOneAcross_mapOne ((sectionAlgebras g).map (homOfLE hle).op).hom
    (scalarSectionMap g k O _ e) (scalarSectionMap_commutes g k O _ e)
    (scalarSectionMap g k O₁ _ e₁) (scalarSectionMap_commutes g k O₁ _ e₁) G G₁ hs
    (b ((ρ ∘ α₁) ∘ σ))

open Langlands.AlgebraicGeometry.Picard in
/-- If a degree-two class with zero function part refines to the first Chern
class of a line bundle, its scalar tangent class is the class of the
normalized transitions of the pulled-back bundle. -/
theorem scalarTangentOverlapClass_of_refinesToFirstChern [Smooth g] [IsSeparated g]
    [Finite V.I₀] [Finite V₁.I₀] [Finite U.I₀]
    (hsurj : Function.Surjective (toStructureH1 g V₁))
    (z : cocyclesTwo g V) (hz : z.val.1 = 0) {L : LineBundle Y} (e : CoverTrivialization V₁ L)
    (he : refinementH2 g V V₁ ρ hρ ((boundariesTwo g V).mkQ z) = firstChernClass g V₁ L e)
    (e₀ : (Scheme.Modules.pullback (closedPoint f)).obj ((LineBundle.pullback a).obj L).obj ≅
      Langlands.SchemeModule.structureModule X) :
    (structureBoundaries f U).mkQ (scalarTangentOverlapCocycle a ha U V (ρ ∘ α₁)
        (refine_chart_le a U V V₁ ρ hρ α₁ hα₁) z hz) =
      (structureBoundaries f U).mkQ
        (structureCocycleOfAllPairs f U (tangentFrameCocycle a U V₁ α₁ hα₁ e e₀)) := by
  let z' : cocyclesTwo g V₁ := ⟨refinementTwoCochain g V V₁ ρ hρ z.val,
    refinementTwoCochain_cycle g V V₁ ρ hρ z.property⟩
  have hz' : z'.val.1 = 0 := by
    funext σ
    change Langlands.Cohomology.Cech.restrictModule (functions g) _ (z.val.1 (ρ ∘ σ)) = 0
    rw [hz, Pi.zero_apply, map_zero]
  have hcls : (boundariesTwo g V₁).mkQ z' = (boundariesTwo g V₁).mkQ
      ⟨firstChernCocycle g V₁ L e, firstChernCocycle_mem_cocyclesTwo g V₁ L e⟩ :=
    (refinementH2_class g V V₁ ρ hρ z).symm.trans he
  have h₁ : scalarTangentOverlapCocycle a ha U V₁ α₁ hα₁ z' hz' =
      scalarTangentOverlapCocycle a ha U V (ρ ∘ α₁) (refine_chart_le a U V V₁ ρ hρ α₁ hα₁) z hz :=
    Subtype.ext (scalarTangentCochainEvaluation_refine a ha U V V₁ ρ hρ α₁ hα₁ 1 z.val.2.1)
  rw [← h₁, scalarTangentOverlapClass_eq_of_degreeTwo_class_eq a ha U V₁ α₁ hα₁ hsurj z' _ hz'
    rfl hcls, scalarTangentOverlapCocycle_firstChern a ha U V₁ α₁ hα₁ e e₀]

end Langlands.AlgebraicGeometry.AffineCechDeRham
