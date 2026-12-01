import Langlands.AlgebraicGeometry.AffineCechDeRhamTangentSections

/-! # Tangent evaluation on Čech cochains of relative one-forms -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)
open Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard.DualNumberThickening

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  {g : Y ⟶ Spec (CommRingCat.of k)} (a : thickening f ⟶ Y) (ha : a ≫ g = projection f ≫ f)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (α : U.I₀ → V.I₀) (hα : ∀ i, projection f ⁻¹ᵁ coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))

include hα in
/-- The chosen chart comparisons for the thickening map extend to every tuple. -/
lemma tangentTuple_le {n : ℕ} (σ : Fin n → U.I₀) :
    projection f ⁻¹ᵁ inter (coverOpens U) σ ≤ a ⁻¹ᵁ inter (coverOpens V) (α ∘ σ) := by
  intro x hx
  simp only [Scheme.Hom.mem_preimage, Cech.mem_inter] at hx ⊢
  exact fun j => hα (σ j) (hx j)

/-- Apply the tangent direction to each one-form pulled back along the thickening map. -/
def tangentCochainEvaluation (p : ℕ) : Cochains V (oneForms g) p →ₗ[k] Cochains U (functions f) p :=
  LinearMap.pi fun σ =>
    (tangentSectionEvaluation a ha (tangentTuple_le a U V α hα σ)).comp (LinearMap.proj (α ∘ σ))

@[simp]
lemma tangentCochainEvaluation_apply (p : ℕ) (b : Cochains V (oneForms g) p)
    (σ : Fin (p + 1) → U.I₀) :
    tangentCochainEvaluation a ha U V α hα p b σ =
      tangentSectionEvaluation a ha (tangentTuple_le a U V α hα σ) (b (α ∘ σ)) :=
  rfl

private lemma tangentSectionEvaluation_natural {T T' : X.Opens} {W W' : Y.Opens}
    (eT : T' ≤ T) (eW : W' ≤ W) (h : projection f ⁻¹ᵁ T ≤ a ⁻¹ᵁ W)
    (h' : projection f ⁻¹ᵁ T' ≤ a ⁻¹ᵁ W') (b : (oneForms g).obj (op W)) :
    (functions f).map (homOfLE eT).op (tangentSectionEvaluation a ha h b) =
      tangentSectionEvaluation a ha h' ((oneForms g).map (homOfLE eW).op b) := by
  let r := ((sectionAlgebras f).map (homOfLE eT).op).hom
  let s := ((sectionAlgebras g).map (homOfLE eW).op).hom
  change r (RelativeForms.epsilonEvaluation (tangentSectionMap a ha h) b) =
    RelativeForms.epsilonEvaluation (tangentSectionMap a ha h') (RelativeForms.mapOne s b)
  exact RelativeForms.epsilonEvaluation_natural (tangentSectionMap a ha h) s r
    (tangentSectionMap a ha h') (tangentSectionMap_natural a ha eT eW h h') b

/-- Tangent evaluation commutes with the Čech differential. -/
theorem cechD_tangentCochainEvaluation (p : ℕ) (b : Cochains V (oneForms g) p) :
    cechD U (functions f) p (tangentCochainEvaluation a ha U V α hα p b) =
      tangentCochainEvaluation a ha U V α hα (p + 1) (cechD V (oneForms g) p b) := by
  funext σ
  rw [cechD_apply, tangentCochainEvaluation_apply, cechD_apply, map_sum]
  simp only [tangentCochainEvaluation_apply, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
  exact tangentSectionEvaluation_natural a ha (inter_le_comp σ j.succAbove)
    (inter_le_comp (α ∘ σ) j.succAbove) (tangentTuple_le a U V α hα (σ ∘ j.succAbove))
    (tangentTuple_le a U V α hα σ) (b ((α ∘ σ) ∘ j.succAbove))

end Langlands.AlgebraicGeometry.AffineCechDeRham
