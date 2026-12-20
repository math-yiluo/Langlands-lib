import Langlands.Endoscopy.Weighted.CorootChamber
import Langlands.Endoscopy.Weighted.InducedCenterProduct
import Langlands.Endoscopy.Weighted.LocalModel

/-! # Stable chambers for the induced subsystems of a Levi interval -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection InducedDiagramProof Multiplicative
open Langlands.GroupScheme.SplitExistence

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M R : Set D.I}

namespace CorootChamber

private theorem dominant_sign {n a b : ℤ} (hn : |b| < n) (ha : 0 < a) : 0 < n * a + b := by
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) ((abs_nonneg b).trans hn.le)
  rw [mul_one] at h
  have := neg_le_abs b
  omega

private theorem polar_zero [Fintype D.I] (z : D.X →ₗ[ℤ] ℤ) (i : D.I) :
    z (D.datum.flip.Polarization (D.datum.coroot i)) = 0 ↔ z (D.datum.root i) = 0 := by
  have h := two_mul_dual_polarization_root D.datum.flip z i
  have h4 := four_le_rootForm_root D.datum.flip i
  have hp : D.datum.flip.RootForm (D.datum.flip.root i) (D.datum.flip.root i) ≠ 0 := by omega
  change z (D.datum.flip.Polarization (D.datum.flip.root i)) = 0 ↔ z (D.datum.flip.coroot i) = 0
  rw [← mul_eq_zero_iff_left (show (2 : ℤ) ≠ 0 by decide), h, mul_eq_zero_iff_left hp]

/-- Refine the cut `z` by the chamber `y` on its zero set, then polarize
on the flipped datum to obtain forms on coroots. -/
theorem of_directions (hr : IsClosedStable ρ R) (hs : S ⊆ R)
    (z y : D.X →ₗ[ℤ] ℤ) (hz : ∀ g x, z ((ρ g).weightEquiv x) = z x)
    (hy : ∀ g x, y ((ρ g).weightEquiv x) = y x)
    (hS : ∀ i ∈ R, i ∈ S ↔ z (D.datum.root i) = 0)
    (hreg : ∀ i ∈ S, y (D.datum.root i) ≠ 0) : Nonempty (CorootChamber ρ S R) := by
  let := Fintype.ofFinite D.I
  obtain ⟨m, hm⟩ := (Set.finite_range fun i => |y (D.datum.root i)|).bddAbove
  let n := m + 1
  have hn (i : D.I) : |y (D.datum.root i)| < n :=
    lt_of_le_of_lt (hm ⟨i, rfl⟩) (lt_add_one m)
  let f := n • z + y
  have hneg (i : D.I) (hi : z (D.datum.root i) < 0) : f (D.datum.root i) < 0 := by
    have h := dominant_sign (a := -z (D.datum.root i)) (b := -y (D.datum.root i))
      (by rw [abs_neg]; exact hn i) (neg_pos.mpr hi)
    rw [mul_neg] at h
    change n * z (D.datum.root i) + y (D.datum.root i) < 0
    omega
  refine ⟨⟨hr, hs, f.comp D.datum.flip.Polarization, ?_, ?_,
    z.comp D.datum.flip.Polarization, ?_, ?_⟩⟩
  · intro i hi
    rw [LinearMap.comp_apply, Ne, polar_zero]
    rcases lt_trichotomy (z (D.datum.root i)) 0 with h|h|h
    · exact (hneg i h).ne
    · change n * z (D.datum.root i) + y (D.datum.root i) ≠ 0
      rw [h, mul_zero, zero_add]
      exact hreg i ((hS i hi).mpr h)
    · exact (dominant_sign (hn i) h).ne'
  · intro g i _
    have he : (ρ g).weightEquiv (D.datum.root i) = D.datum.root ((ρ g).indexEquiv i) :=
      RootPairing.Hom.root_weightMap_apply _ _ _ _
    have hp (j : D.I) : 0 < f (D.datum.flip.Polarization (D.datum.coroot j)) ↔
        0 < f (D.datum.root j) := dual_polarization_root_pos_iff D.datum.flip f j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hp, hp, ← he]
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, hz, hy]
  · intro i _ h
    have hp := (dual_polarization_root_pos_iff D.datum.flip f i).mp h
    have hz' : 0 ≤ z (D.datum.root i) := le_of_not_gt fun h' => (hneg i h').not_ge hp.le
    rw [LinearMap.comp_apply]
    rcases hz'.eq_or_lt with h0|h0
    · exact ((polar_zero z i).mpr h0.symm).ge
    · exact ((dual_polarization_root_pos_iff D.datum.flip z i).mpr h0).le
  · intro i hi
    rw [LinearMap.comp_apply, polar_zero, hS i hi]

end CorootChamber

namespace RootInduction.Cuts
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {E : RootInduction ρ σ S M} (C : E.Cuts ι)

/-- The initial elliptic node itself gives an induction in the larger Levi.
Every subsequent step intersects with another fixed dual kernel. -/
theorem closed {L : ι} (hL : IsLevi D σ (C.roots L)) {R : Node S} (hr : C.Admits L R) :
    IsClosedStable ρ R.val := by
  induction hr with
  | @initial R h =>
    obtain ⟨he, z, hz⟩ := h
    let F : RootInduction ρ σ R.val (C.roots L) := {
      κ := E.κ * z.val
      levi := hL
      twist := fun g => Subgroup.closure_mono (Set.image_mono (C.contains L)) (E.twist g)
      fixed := Subgroup.mul_mem _ E.fixed (E.center_le z.property).1
      roots := fun i => Set.ext_iff.mp hz i
      elliptic := he }
    have hl : IsClosedStable ρ (C.roots L) := by
      refine ⟨?_, levi_stable F⟩
      obtain ⟨y, hy⟩ := hL.1
      rw [hy]
      intro i hi j hj
      change D.datum.toLinearMap (D.datum.root i) y = 0 at hi
      change D.datum.toLinearMap (D.datum.root (D.datum.reflectionPerm i j)) y = 0
      rw [D.datum.root_reflectionPerm, D.datum.reflection_apply, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, hi, smul_zero, sub_zero]
      exact hj
    rw [hz]
    exact hl.inter (isClosedStable_ker ρ F.fixed)
  | @step R _ q ih =>
    exact ih.inter (isClosedStable_ker ρ ((originalSystem D ρ).rep R q.val.val).property.1)

/-- Choose a chamber on an admitted subsystem with the original endoscopic
Levi as a face. -/
def chamber (h : LeviDirections σ M) (hc : E.HasChamber) {L : ι}
    (hL : IsLevi D σ (C.roots L)) {R : Node S} (hr : C.Admits L R) :
    CorootChamber ρ S R.val := by
  apply Nonempty.some
  obtain ⟨z, hz, hm⟩ := h.1
  obtain ⟨y, hy, hs⟩ := hc
  refine CorootChamber.of_directions (C.closed hL hr) R.property z
    (D.datum.flip.toLinearMap y) (E.fixed_cut z hz hm) ?_ ?_ hs
  · intro g x
    change D.datum.toLinearMap ((ρ g).weightEquiv x) y = D.datum.toLinearMap x y
    rw [RootPairing.Equiv.toLinearMap_weightEquiv, hy]
  · intro i hi
    rw [← hm i, ← C.inter hr, Set.mem_inter_iff, and_iff_right hi]

theorem adapted (h : LeviDirections σ M) (hc : E.HasChamber)
    (hl : ∀ L, IsLevi D σ (C.roots L)) : C.Adapted := by
  intro L R hr
  exact (C.chamber h hc (hl L) hr).exists_adapted

end RootInduction.Cuts
end Langlands.Endoscopy.Weighted
