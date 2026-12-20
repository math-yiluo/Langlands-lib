import Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph
import Langlands.Endoscopy.Weighted.LocalExponential.SpectralChart
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Mathlib.Analysis.Normed.Ring.Units

/-! # Spectral criteria for the exponential graph -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LocalExp

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u

variable {K : Type u} [NontriviallyNormedField K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] {p : ℕ}

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X

theorem topUnipotent_matrix {g : rationalPoints G} (hg : IsTopUnipotent p g)
    {n : ℕ} (ρ : MatrixRepresentation G (Fin n)) :
    Tendsto (fun m : ℕ => (ρ.rationalMatrix g).val ^ (p ^ m)) atTop (𝓝 1) := by
  apply tendsto_entries.mpr
  intro i j
  have h := (ρ.continuous_rationalMatrix_entry i j).tendsto (1 : rationalPoints G)
  simpa only [Function.comp_def, map_pow, map_one, Units.val_pow_eq_pow_val,
    Units.val_one] using h.comp hg

private theorem units_limit {A : Type*} [NormedRing A] [CompleteSpace A]
    (g : ℕ → Aˣ)
    (h : Tendsto (fun m => (g m).val) atTop (𝓝 1)) :
    Tendsto g atTop (𝓝 1) := by
  exact Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr h

variable [CompleteSpace K] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open scoped Matrix.Norms.Operator in
/-- Convergence of the power sequence in every representation detects topological unipotence. -/
theorem topUnipotent_of_matrix (g : rationalPoints G)
    (h : ∀ n (ρ : MatrixRepresentation G (Fin n)),
      Tendsto (fun m : ℕ => (ρ.rationalMatrix g).val ^ (p ^ m)) atTop (𝓝 1)) :
    IsTopUnipotent p g := by
  obtain ⟨n,ρ,hρ⟩ := affineLinearEmbeddingStatement K G inferInstance inferInstance
  apply (ρ.isClosedEmbedding_rationalMatrix hρ).isEmbedding.tendsto_nhds_iff.mpr
  rw [map_one]
  refine @units_limit (Matrix (Fin n) (Fin n) K) _
    (FiniteDimensional.complete K (Matrix (Fin n) (Fin n) K))
    (ρ.rationalMatrix ∘ fun m => g ^ (p ^ m)) ?_
  simp only [Function.comp_def, map_pow, Units.val_pow_eq_pow_val]
  exact h n ρ

variable [IsUltrametricDist K] [CharZero K] [NonarchimedeanRing K]
  {E : Type*} [NormedField E] [NormedAlgebra K E] [IsAlgClosed E] [IsUltrametricDist E]
  {R : ℝ} [Fact p.Prime]

theorem of_spectral_bounds
    (hR : 0 < R) (hR1 : R ≤ 1) (hb : ∀ m : ℕ, R ^ (m - 1) ≤ ‖(m.factorial : K)‖)
    (hp : ‖(p : K)‖ < 1)
    (hf : ∀ X, IsTopNilpotent G X → ∀ n (ρ : MatrixRepresentation G (Fin n)) (t : E),
      ((ρ.kernelDifferential K X).charpoly.map (algebraMap K E)).IsRoot t → ‖t‖ < R)
    (hi : ∀ g : rationalPoints G, IsTopUnipotent p g →
      ∀ n (ρ : MatrixRepresentation G (Fin n)) (t : E),
        (((ρ.rationalMatrix g).val - 1).charpoly.map (algebraMap K E)).IsRoot t → ‖t‖ < R) :
    (∀ X, IsTopNilpotent G X →
      (∃! g, IsLieExponential G X g) ∧
      ∀ g, IsLieExponential G X g → IsTopUnipotent p g) ∧
    (∀ g : rationalPoints G, IsTopUnipotent p g →
      ∃! X, IsTopNilpotent G X ∧ IsLieExponential G X g) := by
  have ht : Tendsto (fun m : ℕ => (p : K) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  have hn (m : ℕ) : (p : K) ^ m ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have forward (X) (hX : IsTopNilpotent G X) (n) (ρ : MatrixRepresentation G (Fin n)) :=
    forward_spectral hR hR1 hb hp _ (hf X hX n ρ)
  have lim (X) (hX : IsTopNilpotent G X) (g) (h : IsLieExponential G X g)
      (n) (ρ : MatrixRepresentation G (Fin n)) :
      Tendsto (fun m : ℕ => ((p : K) ^ m)⁻¹ • ((ρ.rationalMatrix g).val ^ (p ^ m) - 1))
        atTop (𝓝 (ρ.kernelDifferential K X)) := by
    obtain ⟨y,hy,hl⟩ := forward X hX n ρ
    rwa [hy.unique (h n ρ)] at hl
  constructor
  · intro X hX
    refine ⟨exists_rational_exp X (fun n ρ => ?_), fun g hg =>
      topUnipotent_of_matrix g (fun n ρ => ?_)⟩
    · obtain ⟨y,hy,_⟩ := forward X hX n ρ
      exact hy.summable
    · have cancel (m : ℕ) := mul_inv_cancel₀ (hn m)
      simpa only [smul_smul, cancel, one_smul, sub_add_cancel, zero_smul, zero_add]
        using (ht.smul (lim X hX g hg n ρ)).add (tendsto_const_nhds (x := 1))
  · intro g hg
    have inv (n) (ρ : MatrixRepresentation G (Fin n)) :=
      inverse_spectral hR hR1 hb hp _ (hi g hg n ρ)
    have hl (n) (ρ : MatrixRepresentation G (Fin n)) : ∃ x,
        Tendsto (fun m : ℕ => ((p : K) ^ m)⁻¹ • ((ρ.rationalMatrix (g ^ (p ^ m))).val - 1))
          atTop (𝓝 x) := by
      obtain ⟨x,_,hx,_⟩ := inv n ρ
      exact ⟨x, by simpa only [map_pow, Units.val_pow_eq_pow_val] using hx⟩
    obtain ⟨X,hX⟩ := exists_tangent_limit (fun m => g ^ (p ^ m)) _ ht hn hl
    simp only [map_pow, Units.val_pow_eq_pow_val] at hX
    have h (n) (ρ : MatrixRepresentation G (Fin n)) :
        Tendsto (fun m : ℕ => ρ.kernelDifferential K X ^ m) atTop (𝓝 0) ∧
        HasSum (fun m : ℕ => (m.factorial : K)⁻¹ • ρ.kernelDifferential K X ^ m)
          (ρ.rationalMatrix g).val := by
      obtain ⟨x,hs,hx,hz⟩ := inv n ρ
      rw [tendsto_nhds_unique (hX n ρ) hx]
      exact ⟨hz,hs⟩
    exact ⟨X, ⟨fun n ρ => (h n ρ).1, fun n ρ => (h n ρ).2⟩,
      fun Y hY => tangent_ext Y X fun n ρ =>
        tendsto_nhds_unique (lim Y hY.1 g hY.2 n ρ) (hX n ρ)⟩

end Langlands.Endoscopy.Weighted.LocalExp
