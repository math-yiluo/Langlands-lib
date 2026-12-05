import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Holomorphic images of open sets of compact complex manifolds

A holomorphic map from an open subset of a compact complex manifold of dimension `d` onto the
whole of `ℂ^r` forces `r ≤ d`: in finitely many charts the map is locally Lipschitz, so its
image has Hausdorff dimension at most `2d`, while `ℂ^r` has Hausdorff dimension `2r`. -/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Langlands.Analysis.SeveralComplex

/-- The real dimension of `ℂ^n`. -/
theorem finrank_real_fin_complex (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Dimension count for holomorphic images.** If a map from a compact complex manifold of
dimension `d` to `ℂ^r` is holomorphic at every point of a set `S` and maps `S` onto `ℂ^r`, then
`r ≤ d`. -/
theorem le_of_image_eq_univ {d r : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M]
    {S : Set M} {Z : M → Fin r → ℂ}
    (hZ : ∀ x ∈ S, ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin r → ℂ) ω Z x)
    (himg : Z '' S = univ) : r ≤ d := by
  classical
  -- finitely many charts cover the manifold
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (Fin d → ℂ) x).source)
    (fun x => (chartAt (Fin d → ℂ) x).open_source)
    (fun y _ => mem_iUnion.2 ⟨y, mem_chart_source _ y⟩)
  let U : M → Set (Fin d → ℂ) := fun x =>
    (chartAt (Fin d → ℂ) x).target ∩ (chartAt (Fin d → ℂ) x).symm ⁻¹' S
  let f : M → (Fin d → ℂ) → Fin r → ℂ := fun x => Z ∘ (chartAt (Fin d → ℂ) x).symm
  have hdiff : ∀ x, ∀ y ∈ U x, ContDiffAt ℂ 1 (f x) y := by
    intro x y hy
    have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (chartAt (Fin d → ℂ) x).symm y :=
      (contMDiffOn_chart_symm (x := x)).contMDiffAt
        ((chartAt (Fin d → ℂ) x).open_target.mem_nhds hy.1)
    have h2 := (hZ _ hy.2).comp y h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).of_le le_top
  have hdim : ∀ x, dimH (f x '' U x) ≤ ((2 * d : ℕ) : ENNReal) := by
    intro x
    calc dimH (f x '' U x) ≤ dimH (U x) := by
          apply dimH_image_le_of_locally_lipschitzOn
          intro y hy
          obtain ⟨K, s, hs, hK⟩ := (hdiff x y hy).exists_lipschitzOnWith
          exact ⟨K, s, nhdsWithin_le_nhds hs, hK⟩
      _ ≤ dimH (univ : Set (Fin d → ℂ)) := dimH_mono (subset_univ _)
      _ = ((2 * d : ℕ) : ENNReal) := by
          rw [Real.dimH_univ_eq_finrank, finrank_real_fin_complex]
  have hcover : (univ : Set (Fin r → ℂ)) ⊆ ⋃ x ∈ (t : Set M), f x '' U x := by
    rw [← himg, Finset.set_biUnion_coe]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.mp (ht (mem_univ z))
    have hinv : (chartAt (Fin d → ℂ) x).symm (chartAt (Fin d → ℂ) x z) = z :=
      (chartAt (Fin d → ℂ) x).left_inv hx
    refine mem_iUnion₂.mpr ⟨x, hxt, chartAt (Fin d → ℂ) x z,
      ⟨(chartAt (Fin d → ℂ) x).map_source hx, ?_⟩, ?_⟩
    · change (chartAt (Fin d → ℂ) x).symm (chartAt (Fin d → ℂ) x z) ∈ S
      rw [hinv]
      exact hz
    · change Z ((chartAt (Fin d → ℂ) x).symm (chartAt (Fin d → ℂ) x z)) = Z z
      rw [hinv]
  have hle : dimH (univ : Set (Fin r → ℂ)) ≤ ((2 * d : ℕ) : ENNReal) := by
    calc _ ≤ dimH (⋃ x ∈ (t : Set M), f x '' U x) := dimH_mono hcover
      _ = ⨆ x ∈ (t : Set M), dimH (f x '' U x) := dimH_bUnion t.countable_toSet _
      _ ≤ _ := iSup₂_le fun x _ => hdim x
  rw [Real.dimH_univ_eq_finrank, finrank_real_fin_complex] at hle
  have := Nat.cast_le.mp hle
  omega

end Langlands.Analysis.SeveralComplex
