import Langlands.AlgebraicGeometry.AffineDeRhamProductCupForms
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroPullback

/-! # Restrictions of projection pullbacks in the cross cup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.Cohomology
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

section Restrictions

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
  (hα : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))

/-- Pull back sections from the image of a subtuple directly to a tuple intersection. -/
abbrev subtupleAlgHomOver {p q : ℕ}
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    tupleSections g V ((α ∘ σ) ∘ θ) →ₐ[R] tupleSections f U σ :=
  sectionAlgHomOver a ha ((inter_le_comp σ θ).trans (Cech.inter_le_preimage a hα (σ ∘ θ)))

private lemma restrictSections_comp_tupleAlgHomOver {p q : ℕ}
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    (restrictSections f U σ θ).comp (tupleAlgHomOver a ha α hα (σ ∘ θ)) =
      subtupleAlgHomOver a ha α hα σ θ := by
  apply DFunLike.ext
  intro x
  change (a.appLE _ _ _ ≫ X.presheaf.map (homOfLE (inter_le_comp σ θ)).op).hom x = _
  rw [Scheme.Hom.appLE_map]
  rfl

/-- Restriction of a pulled-back function cochain evaluates the direct pullback
from the corresponding subtuple. -/
lemma restrictCochain_pullFunctions {p q : ℕ} (c : Cochains V (functions g) p)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    restrictCochain (functions f) (pullFunctions a ha α hα p c) σ θ =
      subtupleAlgHomOver a ha α hα σ θ (c ((α ∘ σ) ∘ θ)) := by
  change ((restrictSections f U σ θ).comp (tupleAlgHomOver a ha α hα (σ ∘ θ)))
    (c ((α ∘ σ) ∘ θ)) = _
  exact DFunLike.congr_fun (restrictSections_comp_tupleAlgHomOver a ha α hα σ θ) _

/-- Restriction of a pulled-back one-form is the Kähler pullback
from the corresponding subtuple. -/
lemma restrictCochain_pullOneForms {p q : ℕ} (c : Cochains V (oneForms g) p)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    restrictCochain (oneForms f) (pullOneForms a ha α hα p c) σ θ =
      mapOne (subtupleAlgHomOver a ha α hα σ θ) (c ((α ∘ σ) ∘ θ)) := by
  let r := tupleAlgHomOver a ha α hα (σ ∘ θ)
  let s := restrictSections f U σ θ
  let x := c ((α ∘ σ) ∘ θ)
  change mapOne s (mapOne r x) = _
  have e := restrictSections_comp_tupleAlgHomOver a ha α hα σ θ
  exact (mapOne_comp r s x).symm.trans (congrArg (fun m => mapOne m x) e)

end Restrictions

section Projections

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
  (hP : IsPullback p₁ p₂ πX πY) (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)

/-- The first projection sends a product chart into the chart of its first index. -/
lemma productAffineCover_le_fstPreimage (i : (productAffineCover hP U V).I₀) :
    coverOpens (productAffineCover hP U V) i ≤ p₁ ⁻¹ᵁ coverOpens U i.1 := by
  rw [coverOpens_productAffineCover]
  exact inf_le_left

/-- The second projection sends a product chart into the chart of its second index. -/
lemma productAffineCover_le_sndPreimage (i : (productAffineCover hP U V).I₀) :
    coverOpens (productAffineCover hP U V) i ≤ p₂ ⁻¹ᵁ coverOpens V i.2 := by
  rw [coverOpens_productAffineCover]
  exact inf_le_right

end Projections

end Langlands.AlgebraicGeometry.AffineCechDeRham
