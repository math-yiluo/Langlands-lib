import Langlands.Stabilization.Ordinary.Spectral.UnitaryHeights
import Langlands.Stabilization.Geometric.LocalCentralEpsilon

/-! # Height slices modulo a central subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Langlands.HarmonicAnalysis Langlands.Stabilization.Local
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [AddCommGroup B]
  {D : HeightChart G B} {Z : Subgroup G} {Q : Type*}

/-- A coordinate map whose fibres are exactly the translates by heights of `Z`.
Surjectivity will be supplied separately by a section. -/
def IsHeightProjection {G : Type*} [Group G] [TopologicalSpace G] {B : Type*}
    [AddCommGroup B] (D : HeightChart G B) (Z : Subgroup G) {Q : Type*} (q : B → Q) : Prop :=
  ∀ x y, q x = q y ↔ ∃ z : Z, x + D.linear (Additive.ofMul z.val) = y

/-- The actual subgroup of height periods, with no saturation by division. -/
def centralPeriods (D : HeightChart G B) (Z : Subgroup G) : AddSubgroup B :=
  (D.linear.comp Z.subtype.toAdditive).range

theorem isHeightProjection_mk (D : HeightChart G B) (Z : Subgroup G) :
    IsHeightProjection D Z (QuotientAddGroup.mk' (centralPeriods D Z)) := by
  intro x y
  change QuotientAddGroup.mk x = (QuotientAddGroup.mk y : B ⧸ centralPeriods D Z) ↔ _
  rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z.toMul, ?_⟩
    change D.linear (Additive.ofMul z.toMul.val) = y - x at hz
    rw [hz, add_sub_cancel]
  · rintro ⟨z, rfl⟩
    refine ⟨Additive.ofMul z, ?_⟩
    rw [add_sub_cancel_left]
    rfl

theorem IsHeightProjection.mem_saturation {q : B → Q} (hq : IsHeightProjection D Z q)
    (x y : B) : x ∈ centralSaturation D Z id {y} ↔ q x = q y :=
  (hq x y).symm

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] {ζ : Z →* Circle}

theorem leftTranslate_slice (φ : centralAc D Z ζ) (z : Z) (x : B) :
    Hecke.TestFunction.leftTranslate z.val (D.slice x φ.val) =
      (ζ z : ℂ) • D.slice (x + D.linear (Additive.ofMul z.val)) φ.val := by
  apply Subtype.ext
  funext a
  obtain ⟨g, rfl⟩ := (Equiv.mulLeft z.val).surjective a
  change D.slice x φ.val (z.val⁻¹ * (z.val * g)) =
    (ζ z : ℂ) * D.slice (x + D.linear (Additive.ofMul z.val)) φ.val (z.val * g)
  rw [inv_mul_cancel_left]
  change HeightChart.point x (D.height g) * φ.val.val g = (ζ z : ℂ) *
    (HeightChart.point (x + D.linear (Additive.ofMul z.val)) (D.height (z.val * g)) *
      φ.val.val (z.val * g))
  rw [height_mul_left, mul_left_comm, (mem_centralAc.mp φ.property).mul_left]
  by_cases h : D.height g = x
  · simp [HeightChart.point, h]
  have hn : D.height g + D.linear (Additive.ofMul z.val) ≠ x + D.linear (Additive.ofMul z.val) :=
    fun he => h (add_right_cancel he)
  simp [HeightChart.point, h, hn]

/-- Evaluate compact slices at a chosen lift of each quotient coordinate. -/
def quotientCoefficient (s : Q → B) (U : Distribution G) (φ : centralAc D Z ζ) (a : Q) : ℂ :=
  U (D.slice (s a) φ.val)

variable {q : B → Q} {s t : Q → B} {U : Distribution G}

theorem slice_eq_of_projection (hq : IsHeightProjection D Z q)
    (hU : ∀ (z : Z) f, U (Hecke.TestFunction.leftTranslate z.val f) = (ζ z : ℂ) * U f)
    (φ : centralAc D Z ζ) {x y : B} (h : q x = q y) :
    U (D.slice x φ.val) = U (D.slice y φ.val) := by
  obtain ⟨z, rfl⟩ := (hq x y).mp h
  apply mul_left_cancel₀ (Circle.coe_ne_zero (ζ z))
  rw [← hU, leftTranslate_slice, map_smul, smul_eq_mul]

theorem quotientCoefficient_apply (hq : IsHeightProjection D Z q)
    (hs : Function.RightInverse s q)
    (hU : ∀ (z : Z) f, U (Hecke.TestFunction.leftTranslate z.val f) = (ζ z : ℂ) * U f)
    (φ : centralAc D Z ζ) (x : B) :
    quotientCoefficient s U φ (q x) = U (D.slice x φ.val) :=
  slice_eq_of_projection hq hU φ (hs _)

theorem quotientCoefficient_eq (hq : IsHeightProjection D Z q)
    (hs : Function.RightInverse s q) (ht : Function.RightInverse t q)
    (hU : ∀ (z : Z) f, U (Hecke.TestFunction.leftTranslate z.val f) = (ζ z : ℂ) * U f)
    (φ : centralAc D Z ζ) : quotientCoefficient s U φ = quotientCoefficient t U φ :=
  funext fun a => slice_eq_of_projection hq hU φ ((hs a).trans (ht a).symm)

/-- Compact support modulo the centre suffices even without an equivariance law for `U`. -/
theorem finite_quotientCoefficient (hq : IsHeightProjection D Z q)
    (hs : Function.RightInverse s q) (U : Distribution G)
    (φ : centralAc D Z ζ) (hc : φ.val ∈ centralCompact D Z ζ) :
    (Function.support (quotientCoefficient s U φ)).Finite := by
  obtain ⟨C, hC, hf⟩ := (mem_centralCompact.mp hc).2
  apply ((finite_height_image D hC).image q).subset
  intro a ha
  by_contra hn
  apply ha
  have hzero : D.slice (s a) φ.val = 0 := by
    apply Subtype.ext
    funext g
    change HeightChart.point (s a) (D.height g) * φ.val.val g = 0
    by_cases hg : φ.val.val g = 0
    · rw [hg, mul_zero]
    have hh : D.height g ≠ s a := by
      intro h
      obtain ⟨z, hz, c, hcc, rfl⟩ := hf (subset_tsupport _ hg)
      apply hn
      refine ⟨D.height c, ⟨c, hcc, rfl⟩, Eq.trans ((hq _ (s a)).mpr ⟨⟨z, hz⟩, ?_⟩) (hs a)⟩
      rwa [height_mul_left] at h
    simp [HeightChart.point, hh]
  rw [quotientCoefficient, hzero, map_zero]

end Langlands.Stabilization.Ordinary.Spectral
