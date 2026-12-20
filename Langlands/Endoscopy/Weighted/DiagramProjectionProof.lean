import Langlands.Endoscopy.Weighted.DiagramProjection
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof

/-! # The character square of a twisted torus diagram: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

namespace DiagramProjection

/-! ### Characters of a cover from its cocharacter map -/

section Cover

variable (L A : BasedDatum.{0,0,0}) {m : A.Y →+ L.Y} (hm : Function.Injective m)
  (hr : LinearMap.range m.toIntLinearMap = corootLattice L)

/-- The cocharacter map of the cover onto the coroot lattice. -/
def coverEquiv : A.Y ≃ₗ[ℤ] corootLattice L :=
  (LinearEquiv.ofInjective m.toIntLinearMap hm).trans (LinearEquiv.ofEq _ _ hr)

theorem coverEquiv_apply (y : A.Y) : (coverEquiv L A hm hr y : L.Y) = m y := rfl

/-- Characters of the cover as integral duals of the coroot lattice, through the
perfect pairing of the cover and the inverse of its cocharacter map. -/
def coverCharacters : A.X ≃+ Module.Dual ℤ (corootLattice L) :=
  (A.datum.toLinearMap.toPerfPair.trans (coverEquiv L A hm hr).symm.dualMap).toAddEquiv

theorem coverCharacters_spec : CoverCharacters L A m (coverCharacters L A hm hr) := by
  intro χ y
  set e := coverCharacters L A hm hr
  have h := congrArg (fun f : Module.Dual ℤ (corootLattice L) => f (coverEquiv L A hm hr y))
    (e.apply_symm_apply (centralPull L χ).2)
  change e (coverRestriction L A e χ) (coverEquiv L A hm hr y) =
    (centralPull L χ).2 (coverEquiv L A hm hr y) at h
  change A.datum.toLinearMap (coverRestriction L A e χ)
      ((coverEquiv L A hm hr).symm (coverEquiv L A hm hr y)) =
    L.datum.toLinearMap χ (coverEquiv L A hm hr y : L.Y) at h
  rw [LinearEquiv.symm_apply_apply, coverEquiv_apply] at h
  exact h

end Cover

/-! ### The rational restriction -/

section Square

variable {D L E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D L E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)

/-- A rational cocharacter of `B` has an integral multiple in the cocharacter lattice. -/
theorem exists_zsmul_eq_ratMap (w : B.YQ) :
    ∃ (s : ℤ) (y : B.Y), s ≠ 0 ∧ s • w = ratMap B.Y y := by
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ B.Y 1) w
  refine ⟨s, y, nonZeroDivisors.coe_ne_zero s, ?_⟩
  rw [← Submonoid.smul_def]
  exact hs

/-- The rational restriction of `ProjectionSquare`: for cover identifications given by
evaluation against `e₁` and `h⁻¹ ∘ e₂`, the transpose of the paired isogeny carries the
restriction of `(φ χ).1` to the restriction of `χ`. -/
theorem restriction (ψ : Isogeny A B) (hψ : IsDiagramIsogeny P ψ)
    {e₁ : A.X ≃+ Module.Dual ℤ (corootLattice L)}
    {e₂ : B.X ≃+ Module.Dual ℤ (corootLattice H)}
    (h₁ : CoverCharacters L A T.e₁ e₁)
    (h₂ : CoverCharacters H B (C.h.symm.toLinearMap.toAddMonoidHom.comp T.e₂) e₂)
    {φ : L.X →+ H.X × Module.Dual ℤ (centralLattice G)} (hφ : IsDiagramTranspose C φ)
    (χ : L.X) :
    ψ.pull (ratMap B.X (coverRestriction H B e₂ (φ χ).1)) =
      ratMap A.X (coverRestriction L A e₁ χ) := by
  apply DiagramIsogeny.pairing_injective A
  have key : ∀ y : A.Y,
      A.pairing (ψ.pull (ratMap B.X (coverRestriction H B e₂ (φ χ).1))) (ratMap A.Y y) =
        A.pairing (ratMap A.X (coverRestriction L A e₁ χ)) (ratMap A.Y y) := by
    intro y
    obtain ⟨s, y', hs, hy'⟩ := exists_zsmul_eq_ratMap (ψ.push (ratMap A.Y y))
    -- the integral relation `s • e₁ y = π (f (e₂ y'))`, evaluated on `χ`
    have hpush : ψ.push.symm (ratMap B.Y y') = s • ratMap A.Y y := by
      rw [← hy', map_zsmul, LinearEquiv.symm_apply_apply]
    have hproj := hψ.project y'
    rw [hpush, map_zsmul] at hproj
    have hχ := congrArg (L.pairing (ratMap L.X χ)) hproj
    rw [map_zsmul] at hχ
    change s • L.pairing (ratMap L.X χ) (ratMap L.Y (T.e₁ y)) = _ at hχ
    rw [DiagramIsogeny.pairing_ratMap, DiagramIsogeny.pairing_ratMap] at hχ
    -- the transpose at the central argument zero
    have ht := hφ χ (C.h.symm (T.e₂ y')) 0
    rw [LinearEquiv.apply_symm_apply, Submodule.coe_zero, map_zero, add_zero, map_zero,
      add_zero] at ht
    have hB := h₂ (φ χ).1 y'
    have hA := h₁ χ y
    rw [ψ.transpose, DiagramIsogeny.pairing_ratMap]
    have hs' : (s : ℚ) ≠ 0 := Int.cast_ne_zero.2 hs
    apply mul_left_cancel₀ hs'
    rw [← smul_eq_mul, ← map_smul, Int.cast_smul_eq_zsmul, hy',
      DiagramIsogeny.pairing_ratMap, hB, hA]
    change ((H.datum.toLinearMap (φ χ).1 (C.h.symm (T.e₂ y')) : ℤ) : ℚ) = _
    rw [← ht, ← hχ, zsmul_eq_mul]
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul q y =>
    have hq : q ⊗ₜ[ℤ] y = q • ratMap A.Y y := by
      change q ⊗ₜ[ℤ] y = q • ((1 : ℚ) ⊗ₜ[ℤ] y)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, key]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

end Square

end DiagramProjection

open DiagramProjection in
/-- Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3 and 6.3:
the cover characters of the two semisimple summands are the integral duals of
the coroot lattices, and every character transpose of the diagram satisfies
the projection square with the paired isogeny. -/
theorem diagramProjection : DiagramProjectionStatement := by
  intro D L E A B H G T P C ψ hψ
  let m₂ : B.Y →+ H.Y := C.h.symm.toLinearMap.toAddMonoidHom.comp T.e₂
  have hm₂ : Function.Injective m₂ := C.h.symm.injective.comp T.inj₂
  have hr₂ : LinearMap.range m₂.toIntLinearMap = corootLattice H := C.secondCover
  refine ⟨coverCharacters L A T.inj₁ C.firstCover, coverCharacters H B hm₂ hr₂,
    coverCharacters_spec L A T.inj₁ C.firstCover, coverCharacters_spec H B hm₂ hr₂, ?_⟩
  intro φ hφ
  exact ⟨fun χ hχ => C.transpose_centers hφ χ hχ,
    restriction C ψ hψ (coverCharacters_spec L A T.inj₁ C.firstCover)
      (coverCharacters_spec H B hm₂ hr₂) hφ⟩

end Langlands.Endoscopy.Weighted
