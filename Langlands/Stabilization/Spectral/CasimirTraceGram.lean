import Langlands.Stabilization.Spectral.CasimirGram
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Trace

/-! # Positivity of Cartan trace pairings with real weights -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Matrix Module Module.End
open scoped ComplexOrder

namespace Langlands.Stabilization.Spectral.CartanCasimir

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The eigenspaces of real eigenvalues span the representation. -/
def RealWeights (T : End ℂ V) : Prop := (⨆ r : ℝ, T.eigenspace (r : ℂ)) = ⊤

private theorem RealWeights.maximal {T : End ℂ V} (h : RealWeights T)
    {μ : ℂ} {x : V} (hx : x ∈ T.maxGenEigenspace μ) :
    ∃ r : ℝ, T x = (r : ℂ) • x := by
  let S := ⨆ ν : ℂ, ⨆ _ : ν ≠ μ, T.maxGenEigenspace ν
  have hd : Disjoint (T.maxGenEigenspace μ) S := T.independent_maxGenEigenspace μ
  have hS (r : ℝ) (hr : (r : ℂ) ≠ μ) : T.eigenspace (r : ℂ) ≤ S :=
    eigenspace_le_maxGenEigenspace.trans
      (le_iSup_of_le (r : ℂ) (le_iSup_of_le hr le_rfl))
  by_cases hμ : ∃ r : ℝ, (r : ℂ) = μ
  · obtain ⟨r, rfl⟩ := hμ
    refine ⟨r, mem_eigenspace_iff.mp ?_⟩
    have ht : ⊤ ≤ T.eigenspace (r : ℂ) ⊔ S := by
      rw [← show (⨆ t : ℝ, T.eigenspace (t : ℂ)) = ⊤ from h]
      refine iSup_le fun t => ?_
      by_cases he : (t : ℂ) = (r : ℂ)
      · rw [he]; exact le_sup_left
      · exact (hS t he).trans le_sup_right
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (ht (Submodule.mem_top (x := x)))
    have hv0 : v = 0 := by
      apply Submodule.disjoint_def.mp hd _ _ hv
      simpa using (T.maxGenEigenspace (r : ℂ)).sub_mem hx (eigenspace_le_maxGenEigenspace hu)
    rwa [hv0, add_zero]
  · have ht : ⊤ ≤ S := by
      rw [← show (⨆ t : ℝ, T.eigenspace (t : ℂ)) = ⊤ from h]
      exact iSup_le fun t => hS t (fun ht => hμ ⟨t, ht⟩)
    have hx0 := Submodule.disjoint_def.mp hd x hx (ht Submodule.mem_top)
    exact ⟨0, by simp [hx0]⟩

variable [FiniteDimensional ℂ V] {n : ℕ}

theorem trace_posSemidef (T : Fin n → End ℂ V)
    (hc : Pairwise fun i j => Commute (T i) (T j)) (hr : ∀ i, RealWeights (T i)) :
    (Matrix.of fun i j => LinearMap.trace ℂ V (T i * T j)).PosSemidef := by
  classical
  have htop (i) : (⨆ μ, (T i).maxGenEigenspace μ) = ⊤ := by
    apply top_unique
    rw [← show (⨆ r : ℝ, (T i).eigenspace (r : ℂ)) = ⊤ from hr i]
    exact iSup_le fun r => eigenspace_le_maxGenEigenspace.trans (le_iSup _ (r : ℂ))
  let S := {x : V | ∀ i, ∃ r : ℝ, T i x = (r : ℂ) • x}
  have hspan : ⊤ ≤ Submodule.span ℂ S := by
    rw [← iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute T hc htop]
    exact iSup_le fun χ x hx => Submodule.subset_span fun i =>
      (hr i).maximal ((iInf_le (fun j => (T j).maxGenEigenspace (χ j)) i) hx)
  let b := Basis.ofSpan hspan
  let : Fintype _ := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ V)
  have he (k : _) (i : Fin n) : ∃ r : ℝ, T i (b k) = (r : ℂ) • b k :=
    (Basis.ofSpan_subset hspan (Set.mem_range_self k) : b k ∈ S) i
  choose w hw using he
  let W := Matrix.of fun k i => (w k i : ℂ)
  suffices Matrix.of (fun i j => LinearMap.trace ℂ V (T i * T j)) = Wᴴ * W by
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  ext i j
  rw [Matrix.of_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply, hw, map_smul, hw,
    map_smul, map_smul, Basis.repr_self]
  simp [W, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrixTrace_posSemidef (T : Fin n → Matrix ι ι ℂ)
    (hc : Pairwise fun i j => Commute (T i) (T j)) (hr : ∀ i, RealWeights (T i).toLin') :
    (Matrix.of fun i j => Matrix.trace (T i * T j)).PosSemidef := by
  have h := trace_posSemidef (fun i => (T i).toLin')
    (fun i j hij => (hc hij).map Matrix.toLinAlgEquiv') hr
  have he (i j) : (T i).toLin' * (T j).toLin' = (T i * T j).toLin' :=
    (map_mul Matrix.toLinAlgEquiv' (T i) (T j)).symm
  simpa only [he, Matrix.trace_toLin'_eq] using h

/-- A nonnegative weighted sum of trace forms in Cartan coordinates. -/
theorem nonnegative_of_trace_sum {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} (B : CartanCasimir H)
    (b : Basis (Fin n) ℂ H) {P : Type*} [Fintype P] {I : P → Type*}
    [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    (c : P → ℂ) (hc : ∀ v, 0 ≤ c v)
    (T : ∀ v, Fin n → Matrix (I v) (I v) ℂ)
    (hcomm : ∀ v, Pairwise fun i j => Commute (T v i) (T v j))
    (hr : ∀ v i, RealWeights (T v i).toLin')
    (hB : ∀ i j, B.form (b i).val (b j).val =
      ∑ v, c v * Matrix.trace (T v i * T v j)) :
    B.Nonnegative b := by
  apply B.nonnegative_of_gram b
  have he : B.gram b = ∑ v, c v • Matrix.of (fun i j => Matrix.trace (T v i * T v j)) := by
    ext i j
    simp only [gram, LinearMap.BilinForm.toMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    exact hB i j
  rw [he]
  exact Matrix.posSemidef_sum _ fun v _ => (matrixTrace_posSemidef _ (hcomm v) (hr v)).smul (hc v)

end Langlands.Stabilization.Spectral.CartanCasimir
