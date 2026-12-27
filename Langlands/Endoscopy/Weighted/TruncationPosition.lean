import Langlands.Endoscopy.Weighted.FaceLatticeSpectrum
import Mathlib.LinearAlgebra.Countable

/-! # Lifting almost every truncation parameter into general position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory Nonstandard
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

namespace Truncation
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι Y : Type*} (W : ι → Submodule ℝ E) (v : Y → E)

/-- Avoid all projected lattice points in the nonzero spaces of the family. -/
def GeneralPosition (η : E) : Prop :=
  ∀ i, W i ≠ ⊥ → ∀ y, (W i).orthogonalProjectionOnto η ≠ (W i).orthogonalProjectionOnto (v y)

variable [Countable ι] [Countable Y]

theorem ae_generalPosition_affine [MeasurableSpace V] [BorelSpace V] (s : V →ᵃ[ℝ] E)
    (h : ∀ i, W i ≠ ⊥ → ∀ y, ∃ x, (W i).orthogonalProjectionOnto (s x) ≠
      (W i).orthogonalProjectionOnto (v y)) :
    ∀ᵐ x ∂volume, GeneralPosition W v (s x) := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : W i = ⊥
  · exact Filter.Eventually.of_forall fun _ h' => (h' hi).elim
  suffices ∀ᵐ x ∂volume, ∀ y, (W i).orthogonalProjectionOnto (s x) ≠
      (W i).orthogonalProjectionOnto (v y) from this.mono fun _ hx _ => hx
  apply ae_all_iff.mpr
  intro y
  let p := (W i).orthogonalProjectionOnto
  let F := ({p (v y)} : AffineSubspace ℝ (W i)).comap (p.toLinearMap.toAffineMap.comp s)
  have hm (x : V) : x ∈ F ↔ p (s x) = p (v y) := by
    unfold F
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff]
    rfl
  have hF : F ≠ ⊤ := by
    obtain ⟨x, hx⟩ := h i hi y
    exact fun he => hx ((hm x).mp (by rw [he]; exact AffineSubspace.mem_top _ _ _))
  have hnull : ∀ᵐ x ∂volume, x ∉ F := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_affineSubspace volume F hF
  exact hnull.mono fun x hx he => hx ((hm x).mpr he)

variable [MeasurableSpace E] [BorelSpace E]

theorem ae_generalPosition : ∀ᵐ η ∂volume, GeneralPosition W v η := by
  apply ae_generalPosition_affine W v (AffineMap.id ℝ E)
  intro i hi y
  have : Nontrivial (W i) := Submodule.nontrivial_iff_ne_bot.mpr hi
  obtain ⟨u, hu⟩ := exists_ne ((W i).orthogonalProjectionOnto (v y))
  exact ⟨u.val, fun he => hu (((W i).orthogonalProjectionOnto_mem_subspace_eq_self u).symm.trans he)⟩

/-- Choose a section through one good point. Its image is contained in none
of the excluded affine subspaces, even for walls parallel to a fibre. -/
theorem ae_lift_generalPosition (A : Submodule ℝ E) :
    ∀ᵐ ξ : A ∂volume, ∃ η, GeneralPosition W v η ∧ A.orthogonalProjectionOnto η = ξ := by
  obtain ⟨z, hz⟩ := (ae_generalPosition W v).exists
  let p := A.orthogonalProjectionOnto
  let s : A →ᵃ[ℝ] E := A.subtype.toAffineMap + AffineMap.const ℝ A (z - (p z).val)
  have hsz : s (p z) = z := by
    change (p z).val + (z - (p z).val) = z
    abel
  have hs : ∀ᵐ ξ ∂volume, GeneralPosition W v (s ξ) := by
    apply ae_generalPosition_affine
    intro i hi y
    exact ⟨p z, by rw [hsz]; exact hz i hi y⟩
  filter_upwards [hs] with ξ hξ
  refine ⟨s ξ, hξ, ?_⟩
  change A.orthogonalProjectionOnto (ξ.val + (z - (p z).val)) = ξ
  unfold p
  rw [map_add, map_sub, A.orthogonalProjectionOnto_mem_subspace_eq_self,
    A.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self, add_zero]

end Truncation

namespace InvariantCut
open InvariantFrame
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {h : InvariantCut σ M}

/-- Test the relative central spaces of all subfamilies of the row roots.
The common central directions at `N` are removed before testing. -/
def InGeneralPosition (e : V ≃ₗ[ℝ] RealCocharacters D)
    (T : LeviRootRow (h.fixedSpaces e) ⊤) (N : h.Interval) (η : ambient e σ) : Prop :=
  Truncation.GeneralPosition
    (fun U : ↥T.R.powerset => centralSpace U.val ⊓ ((h.fixedSpaces e).flat N)ᗮ)
    (fun y : D.Y => (ambient e σ).orthogonalProjectionOnto (vector e y)) η

theorem ae_lift_inGeneralPosition [MeasurableSpace V] [BorelSpace V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (T : LeviRootRow (h.fixedSpaces e) ⊤) (N : h.Interval) :
    let A := (h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat N)ᗮ
    ∀ᵐ ξ : A ∂volume, ∃ η, InGeneralPosition e T N η ∧ A.orthogonalProjectionOnto η = ξ := by
  have : Countable D.Y := Finsupp.Countable.of_moduleFinite (R := ℤ)
  exact Truncation.ae_lift_generalPosition
    (fun U : ↥T.R.powerset => centralSpace U.val ⊓ ((h.fixedSpaces e).flat N)ᗮ)
    (fun y : D.Y => (ambient e σ).orthogonalProjectionOnto (vector e y)) _

end InvariantCut

end Langlands.Endoscopy.Weighted
