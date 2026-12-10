import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.IwasawaNilpotentRemainder

/-! # Uniform exponential decay in the Iwasawa nilpotent remainder -/

noncomputable section

open Langlands.LinearLieGroup Langlands.Shimura Set

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open private nilpotentCoordinate adjoint_exp_eigen from
  Langlands.Representation.RealReductive.IwasawaNilpotentRemainder


universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

private def nilpotentRemainderVector {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split) (t : Fin n → ℝ) (g : G) : R.lieAlgebra :=
  ∑ i, (t i * (Real.exp (α i (d.projection g)) * b.repr (nilpotentCoordinate d g) i)) •
    (b i : R.lieAlgebra)

private theorem exp_nilpotentRemainderVector {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    (X : d.split) (g : G) :
    R.exp (d.nilpotentRemainderVector b α (fun i => Real.exp (-α i X)) g) =
      d.iwasawaNilpotentRemainder X g := by
  let A := d.projection g - X
  let a := R.exp (A : R.lieAlgebra)
  have hsum : (∑ i, b.repr (nilpotentCoordinate d g) i • (b i : R.lieAlgebra)) =
      (nilpotentCoordinate d g : R.lieAlgebra) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg (Submodule.subtype 𝔫 : 𝔫 → R.lieAlgebra)
        (b.sum_repr (nilpotentCoordinate d g))
  have had : R.adjoint a (nilpotentCoordinate d g : R.lieAlgebra) =
      d.nilpotentRemainderVector b α (fun i => Real.exp (-α i X)) g := by
    conv_lhs => rw [← hsum]
    simp only [map_sum, map_smul, a, adjoint_exp_eigen (hroot _ _), smul_smul,
      nilpotentRemainderVector]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [show α i A = α i (d.projection g) + -α i X by simp [A, sub_eq_add_neg],
      Real.exp_add]
    ring
  rw [← had, RealReductiveGroup.exp_adjoint_eq]
  rfl

theorem exists_iwasawaNilpotentRemainder_exp_bound {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    {S : Set G} (hS : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ (X : d.split) (s : ℝ), (∀ i, s ≤ α i X) → ∀ g ∈ S,
      ∃ Y : R.lieAlgebra, R.exp Y = d.iwasawaNilpotentRemainder X g ∧
        ‖Y‖ ≤ B * Real.exp (-s) := by
  let c (i : Fin n) (g : G) :=
    ‖(Real.exp (α i (d.projection g)) * b.repr (nilpotentCoordinate d g) i) •
      (b i : R.lieAlgebra)‖
  have hN : Continuous (nilpotentCoordinate d) :=
    continuous_fst.comp (continuous_snd.comp d.homeomorph.symm.continuous)
  have hc (i : Fin n) : Continuous (c i) :=
    (((((α i).continuous_of_finiteDimensional.comp d.continuous_projection).rexp).mul
      ((b.coord i).continuous_of_finiteDimensional.comp hN)).smul continuous_const).norm
  have hBound (i : Fin n) : ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, c i g ≤ M := by
    obtain ⟨M, hM⟩ := (hS.image (hc i)).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun g hg => (hM ⟨g, hg, rfl⟩).trans (le_max_left _ _)⟩
  choose M hM hC using hBound
  have hsum : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hM i
  refine ⟨1 + ∑ i, M i, by linarith, ?_⟩
  intro X s hs g hg
  refine ⟨d.nilpotentRemainderVector b α (fun i => Real.exp (-α i X)) g,
    d.exp_nilpotentRemainderVector b α hroot X g, ?_⟩
  unfold nilpotentRemainderVector
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, M i * Real.exp (-s) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact mul_le_mul (hC i g hg) (Real.exp_le_exp.mpr (neg_le_neg (hs i)))
        (Real.exp_nonneg _) (hM i)
    _ = (∑ i, M i) * Real.exp (-s) := (Finset.sum_mul ..).symm
    _ ≤ (1 + ∑ i, M i) * Real.exp (-s) := by gcongr; linarith

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
