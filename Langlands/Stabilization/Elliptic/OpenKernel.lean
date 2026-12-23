import Langlands.Endoscopy.Parameter.LocalGL
import Mathlib.Analysis.Matrix.Normed
import Mathlib.FieldTheory.KrullTopology

/-! # Continuous homomorphisms into `GL_n(ℂ)` with open kernel

The group `GL_n(ℂ)` has no small subgroups: some neighbourhood of the identity contains
no subgroup other than the trivial one. Hence a continuous homomorphism into `GL_n(ℂ)`
from a topological group whose neighbourhoods of the identity contain open subgroups,
such as an absolute Galois group, is trivial on an open subgroup.
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open Langlands.Endoscopy.Parameter Topology
open scoped Matrix.Norms.Operator

set_option autoImplicit false

/-- Every neighbourhood of the identity contains an open subgroup. -/
def HasSmallOpenSubgroups (W : Type*) [Group W] [TopologicalSpace W] : Prop :=
  ∀ s ∈ 𝓝 (1 : W), ∃ U : Subgroup W, IsOpen (U : Set W) ∧ (U : Set W) ⊆ s

private theorem norm_sq_sub_one_ge {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (hY : ‖Y‖ < 1 / 2) :
    3 / 2 * ‖Y‖ ≤ ‖(1 + Y) * (1 + Y) - 1‖ := by
  have he : (1 + Y) * (1 + Y) - 1 = (2 : ℂ) • Y + Y * Y := by
    rw [two_smul]; noncomm_ring
  have h2 : ‖(2 : ℂ) • Y‖ = 2 * ‖Y‖ := by
    rw [norm_smul]; norm_num
  have hm : ‖Y * Y‖ ≤ ‖Y‖ * ‖Y‖ := norm_mul_le Y Y
  have hn : 0 ≤ ‖Y‖ := norm_nonneg Y
  rw [he]
  have := norm_sub_norm_le ((2 : ℂ) • Y + Y * Y) (Y * Y)
  have h3 : ‖(2 : ℂ) • Y‖ ≤ ‖(2 : ℂ) • Y + Y * Y‖ + ‖Y * Y‖ := by
    simpa using norm_sub_le ((2 : ℂ) • Y + Y * Y) (Y * Y)
  nlinarith

/-- `GL_n(ℂ)` has no small subgroups. -/
theorem complexGL_noSmallSubgroups (n : ℕ) :
    ∃ N ∈ 𝓝 (1 : ComplexGL n), ∀ H : Subgroup (ComplexGL n), (H : Set (ComplexGL n)) ⊆ N →
      H = ⊥ := by
  let N : Set (ComplexGL n) := {g | ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2}
  have hN : N ∈ 𝓝 (1 : ComplexGL n) := by
    have hc : Continuous fun g : ComplexGL n => ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ :=
      (Units.continuous_val.sub continuous_const).norm
    exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
  refine ⟨N, hN, fun H hH => ?_⟩
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have hpow : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
      ‖((g ^ (2 ^ k) : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ‖((g ^ (2 ^ k) : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2 :=
        hH (H.pow_mem hg _)
      have he : ((g ^ (2 ^ (k + 1)) : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) =
          (1 + (((g ^ (2 ^ k) : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) - 1)) *
            (1 + (((g ^ (2 ^ k) : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) - 1)) := by
        rw [add_sub_cancel, pow_succ, pow_mul, sq, Units.val_mul]
      have := norm_sq_sub_one_ge _ hk
      rw [he, pow_succ]
      nlinarith [norm_nonneg ((g : Matrix (Fin n) (Fin n) ℂ) - 1),
        pow_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) k]
  by_contra hne
  have hpos : 0 < ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h => hne (Units.ext h)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    ((1 / 2) / ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  have h1 := hpow k
  have h2 : ‖((g ^ (2 ^ k) : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2 :=
    hH (H.pow_mem hg _)
  rw [div_lt_iff₀ hpos] at hk
  linarith

/-- A continuous homomorphism into `GL_n(ℂ)` is trivial on an open subgroup. -/
theorem exists_openSubgroup_le_ker {W : Type*} [Group W] [TopologicalSpace W]
    (hW : HasSmallOpenSubgroups W) {n : ℕ} (f : W →* ComplexGL n) (hf : Continuous f) :
    ∃ U : Subgroup W, IsOpen (U : Set W) ∧ U ≤ f.ker := by
  obtain ⟨N, hN, hsmall⟩ := complexGL_noSmallSubgroups n
  have hpre : f ⁻¹' N ∈ 𝓝 (1 : W) := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact hN
  obtain ⟨U, hU, hUs⟩ := hW _ hpre
  refine ⟨U, hU, fun w hw => ?_⟩
  have hb := hsmall (U.map f) (by
    rintro _ ⟨u, hu, rfl⟩
    exact hUs hu)
  have : f w ∈ U.map f := ⟨w, hw, rfl⟩
  rw [hb, Subgroup.mem_bot] at this
  exact this

/-- Absolute Galois groups, with the Krull topology, have small open subgroups. -/
theorem galois_hasSmallOpenSubgroups (F : Type*) [Field F] :
    HasSmallOpenSubgroups Gal(AlgebraicClosure F/F) := by
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) s).mp hs
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, hEs⟩

end Langlands.Stabilization.Elliptic
