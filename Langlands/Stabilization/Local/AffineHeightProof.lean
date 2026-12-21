import Langlands.Stabilization.Local.AffineHeight

/-! # Translation on the affine height quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local

open Endoscopy GroupScheme

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : GroupScheme (Spec (CommRingCat.of F))}
  (τ : M ≅ M) {X : Type v} (B : TwistedSpace (rationalPoints M) X)

private theorem affineHeight_chart (δ : X) (m : rationalPoints M) :
    affineHeight τ B δ (B.left m δ) = (leviHeight τ).rangeRestrict (Additive.ofMul m) := by
  change affineHeight τ B δ (B.chart δ m) = _
  rw [affineHeight, Equiv.symm_apply_apply]

private theorem affineHeight_left (δ : X) (m : rationalPoints M) (x : X) :
    affineHeight τ B δ (B.left m x) =
      (leviHeight τ).rangeRestrict (Additive.ofMul m) + affineHeight τ B δ x := by
  obtain ⟨n, rfl⟩ := (B.left_bijective δ).2 x
  rw [← B.mul_left, affineHeight_chart, affineHeight_chart, ← map_add]
  rfl

private theorem leviHeight_twist (m : rationalPoints M) :
    (leviHeight τ).rangeRestrict (Additive.ofMul (rationalPoints.map τ.hom m)) =
      (leviHeight τ).rangeRestrict (Additive.ofMul m) := by
  apply Subtype.ext
  ext χ
  change (localHeight M (rationalPoints.map τ.hom m)).toAdd χ.val =
    (localHeight M m).toAdd χ.val
  have h : characterRestrict τ.hom χ.val = χ.val := sub_eq_zero.mp χ.property
  rw [← localHeight_restrict, h]

private theorem affineHeight_right (δ : X)
    (hδ : ∀ m, B.ad δ m = rationalPoints.map τ.hom m) (m : rationalPoints M) (x : X) :
    affineHeight τ B δ (B.right x m) =
      affineHeight τ B δ x + (leviHeight τ).rangeRestrict (Additive.ofMul m) := by
  obtain ⟨n, rfl⟩ := (B.left_bijective δ).2 x
  have h : B.right δ m = B.left (B.ad δ m) δ :=
    ((B.chart δ).apply_symm_apply (B.right δ m)).symm
  rw [B.commute, h, hδ, affineHeight_left, affineHeight_chart, affineHeight_chart,
    leviHeight_twist]

private theorem affineHeight_orbits (δ : X) :
    ∃ e : Quotient (heightOrbits τ B) ≃ ↥(heightLattice τ),
      ∀ x, e (Quotient.mk _ x) = affineHeight τ B δ x := by
  have he (x y : X) : (heightOrbits τ B).r x y ↔
      affineHeight τ B δ x = affineHeight τ B δ y := by
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hz : (leviHeight τ).rangeRestrict (Additive.ofMul m) = 0 := Subtype.ext hm
      rw [affineHeight_left, hz, zero_add]
    · obtain ⟨m, rfl⟩ := (B.left_bijective x).2 y
      rw [affineHeight_left]
      intro h
      exact ⟨m, congrArg Subtype.val (add_right_cancel (h.symm.trans (zero_add _).symm)), rfl⟩
  let f := Quotient.lift (s := heightOrbits τ B) (affineHeight τ B δ) (fun x y => (he x y).mp)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound ((he x y).mpr h)
    · rintro ⟨_, m, rfl⟩
      exact ⟨Quotient.mk _ (B.left m.toMul δ), affineHeight_chart τ B δ m.toMul⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

theorem affineHeightQuotient : AffineHeightStatement.{u,v} := by
  intro F _ _ _ _ _ M τ X B δ hδ
  refine ⟨fun m χ => exp_localHeight M m χ.val, affineHeight_left τ B δ,
    affineHeight_right τ B δ hδ, ?_, ?_, affineHeight_orbits τ B δ⟩
  · intro m x
    rw [TwistedSpace.conj, affineHeight_right τ B δ hδ, affineHeight_left,
      show Additive.ofMul m⁻¹ = -Additive.ofMul m from rfl, map_neg]
    abel
  · intro δ' x
    obtain ⟨m, rfl⟩ := (B.left_bijective δ').2 x
    rw [affineHeight_chart, affineHeight_left, add_sub_cancel_right]

end Langlands.Stabilization.Local
