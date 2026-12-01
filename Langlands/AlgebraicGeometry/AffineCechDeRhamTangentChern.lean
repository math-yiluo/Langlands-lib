import Langlands.AlgebraicGeometry.AffineCechDeRhamTangentOverlap
import Langlands.AlgebraicGeometry.AffineCechDeRhamTangentFrames
import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChernH2
import Langlands.AbelianScheme.ArtinianHodgeAllPairs

/-! # The first Chern cocycle evaluated in a tangent direction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_apply)

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.AlgebraicGeometry.Modules.CechResolution
open Langlands.SchemeModule

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  {g : Y ⟶ Spec (CommRingCat.of k)} (a : thickening f ⟶ Y) (ha : a ≫ g = projection f ≫ f)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (α : U.I₀ → V.I₀) (hα : ∀ i, projection f ⁻¹ᵁ coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))
  {L : LineBundle Y} (e : CoverTrivialization V L)
  (e₀ : (Scheme.Modules.pullback (closedPoint f)).obj ((LineBundle.pullback a).obj L).obj ≅
    structureModule X)

/-- The actual pulled-back frames, normalized against the reduction
trivialization using lifts of units on the original scheme. -/
def tangentNormalizedFrames (i : U.I₀) :
    LocalFrame ((LineBundle.pullback a).obj L) (thickenedOpens f (coverOpens U) i) :=
  normalizeThickenedFrame f e₀ ((e (α i)).pullbackOn a (hα i))

lemma reducedCoefficient_tangentNormalizedFrames (i : U.I₀) :
    reducedCoefficient f (coverOpens U i) ((LineBundle.pullback a).obj L).obj e₀
      (tangentNormalizedFrames a U V α hα e e₀ i).frame = 1 :=
  reducedCoefficient_normalizeThickenedFrame f e₀ _

variable [Finite U.I₀]

/-- The coefficients of the actual normalized transitions of the tangent pullback. -/
def tangentFrameCocycle :
    allPairsCocycles (OModulePresheaf.ofModules f (Langlands.Scheme.Modules.structureSheaf X))
      (orderedCoverOfAffineCover U) :=
  let s := tangentNormalizedFrames a U V α hα e e₀
  ⟨frameCoefficientCochain f (coverOpens U) _ (fun i => (s i).frame) (fun i => (s i).isFrameOn),
    isCocycle_frameCoefficientCochain f (coverOpens U) _ e₀ _ _
      (reducedCoefficient_tangentNormalizedFrames a U V α hα e e₀)⟩

/-- Evaluating the logarithmic first Chern cocycle gives the function cocycle of
the normalized transitions of the actual pulled-back line bundle. -/
theorem tangentOverlapCocycle_firstChern :
    tangentOverlapCocycle a ha U V α hα
        ⟨firstChernCocycle g V L e, firstChernCocycle_mem_cocyclesTwo g V L e⟩ rfl =
      structureCocycleOfAllPairs f U (tangentFrameCocycle a U V α hα e e₀) := by
  apply Subtype.ext
  funext σ
  let W := inter (coverOpens U) σ
  let h₁ : W ≤ coverOpens U (σ 0) := inter_le_apply σ 0
  let h₂ : W ≤ coverOpens U (σ 1) := inter_le_apply σ 1
  let s := tangentNormalizedFrames a U V α hα e e₀
  let u := transitionUnit e (α ∘ σ)
  let h := tangentTuple_le a U V α hα σ
  let x := (e (α (σ 0))).pullbackOn a (hα (σ 0))
  let y := (e (α (σ 1))).pullbackOn a (hα (σ 1))
  let gxy := LocalFrame.transition x y
    ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂)
  have hxy : gxy = Units.map
      (a.appLE (inter (coverOpens V) (α ∘ σ)) (projection f ⁻¹ᵁ W) h).hom.toMonoidHom u :=
    LocalFrame.transition_pullbackOn a (e (α (σ 0))) (e (α (σ 1)))
      (inter_le_apply (α ∘ σ) 0) (inter_le_apply (α ∘ σ) 1) (hα (σ 0)) (hα (σ 1))
      ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂) h
  have hn := unitCoefficient_transition_normalizeThickenedFrame f e₀ x y h₁ h₂
  let q := CocycleGluing.frameCocycle (fun i => (s i).frame) (fun i => (s i).isFrameOn) (σ 0) (σ 1)
  have hq := LocalFrame.transition_eq_restrict_frameCocycle s
    ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂)
  have hres := unitCoefficient_naturality f (le_inf h₁ h₂) q
  have hc := tangentSectionEvaluation_dlog a ha h u
  change tangentSectionEvaluation a ha h (dlogSection g u) =
    X.presheaf.map (homOfLE (le_inf h₁ h₂)).op
      (unitCoefficient f (coverOpens U (σ 0) ⊓ coverOpens U (σ 1)) q).toAdd
  exact hc.trans ((congrArg (fun z => (unitCoefficient f W z).toAdd) hxy.symm).trans
    ((congrArg Multiplicative.toAdd hn.symm).trans
      ((congrArg (fun z => (unitCoefficient f W z).toAdd) hq).trans
        (congrArg Multiplicative.toAdd hres))))

end Langlands.AlgebraicGeometry.AffineCechDeRham
