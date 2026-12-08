import Langlands.Representation.RealReductive.Instances.ConnectedRealPoints
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! # Connected real points of `GL_n(ℂ)` -/

noncomputable section

open Set Topology

set_option autoImplicit false

namespace Langlands.RealReductive

/-- `GL_n(ℂ)` has connected real points. The complex affine line through the identity
and a specified matrix unit meets the singular locus in at most finitely many parameters. -/
theorem glComplexConnectedRealPoints : GLComplexConnectedRealPointsStatement := by
  intro n
  classical
  let M := Matrix (Fin n) (Fin n) ℂ
  let := moduleNormedRing M
  let := moduleNormedAlgebra M
  let := moduleNormedRing_completeSpace M
  refine ⟨?_, ?_⟩
  · rw [glComplex.toUnits_eq, glComplex.hull_eq]
    exact (Subgroup.eq_top_iff' _).mpr (fun g => ⟨g, rfl⟩)
  intro p _ hzero u hu
  let L (z : ℂ) : M := 1 + z • ((u : M) - 1)
  let coefficients : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    ((u : M) - 1).map (Polynomial.C : ℂ →+* Polynomial ℂ)
  let P : Polynomial ℂ := Matrix.det
    (1 + (Polynomial.X : Polynomial ℂ) • coefficients)
  have hL (z : ℂ) : P.eval z = (L z).det := by
    unfold P
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    simp [L, coefficients, Matrix.map_add, Matrix.map_one]
    ext i j
    change (Polynomial.X * Polynomial.C (((u : M) - 1) i j)).eval z =
      z * (((u : M) - 1) i j)
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hL1 : L 1 = (u : M) := by simp [L, add_comm (1 : M)]
  have h0 : P.eval 0 = 1 := by rw [hL]; simp [L]
  have h1 : P.eval 1 ≠ 0 := by
    rw [hL, hL1]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (u : M)).mp u.isUnit)
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at h0
    exact zero_ne_one h0
  let S := {z : ℂ | P.IsRoot z}ᶜ
  have hs : IsPathConnected S := (Polynomial.finite_setOfPred_isRoot hP).countable
    |>.isPathConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
      norm_num)
  have hz0 : (0 : ℂ) ∈ S := by simp [S, Polynomial.IsRoot, h0]
  have hz1 : (1 : ℂ) ∈ S := h1
  have hunit (z : S) : IsUnit (L z) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hL z ▸ z.2))
  let f (z : S) : (glComplex n).hull := ⟨(hunit z).unit, by
    rw [glComplex.hull_eq]; exact Subgroup.mem_top _⟩
  have hcont : Continuous f := by
    apply Continuous.subtype_mk
    apply (Units.isOpenEmbedding_val (R := M)).isEmbedding.continuous_iff.mpr
    change Continuous (fun z : S => ↑(hunit z).unit : S → M)
    simp only [IsUnit.unit_spec]
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hf0 : f ⟨0, hz0⟩ = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ↑(hunit ⟨0, hz0⟩).unit = (1 : M)
    simp [L]
  have hf1 : f ⟨1, hz1⟩ = ⟨u, hu⟩ := by
    apply Subtype.ext
    apply Units.ext
    change ↑(hunit ⟨1, hz1⟩).unit = (u : M)
    rw [IsUnit.unit_spec, hL1]
  let := Subtype.preconnectedSpace hs.isConnected.isPreconnected
  exact hzero ⟨u, hu⟩ ((isPreconnected_range hcont).subset_connectedComponent
    ⟨⟨0, hz0⟩, hf0⟩ ⟨⟨1, hz1⟩, hf1⟩)

end Langlands.RealReductive
