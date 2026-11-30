import Langlands.Group.GL.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-! # Powers preserve the identity neighborhood filter of a linear group -/

namespace Langlands.KazhdanPatterson

open Filter
open scoped Topology

/-- The power map sends the identity neighborhood filter to itself. -/
def PowerMapOpenAtOne (G : Type*) [Monoid G] [TopologicalSpace G] (e : ℕ) : Prop :=
  Filter.map (fun g : G => g ^ e) (𝓝 1) = 𝓝 1

variable {F R : Type*} [NontriviallyNormedField F]
  [NormedRing R] [NormedAlgebra F R]

/-- Mathlib's `hasStrictFDerivAt_pow'` at the identity: the derivative is multiplication
by the exponent. -/
private theorem hasStrictFDerivAt_pow_one (e : ℕ) :
    HasStrictFDerivAt (fun x : R => x ^ e) ((e : F) • ContinuousLinearMap.id F R) (1 : R) := by
  have h := hasStrictFDerivAt_pow' (𝕜 := F) (𝔸 := R) e (x := 1)
  simp only [one_pow, one_smul, Finset.sum_const, Finset.card_range] at h
  convert h using 1
  ext x
  simp [Nat.cast_smul_eq_nsmul]

/-- Powers with nonzero exponent in the scalar field are locally open at the unit. -/
theorem powerMapOpenAtOne_units [CompleteSpace R] (e : ℕ) (he : (e : F) ≠ 0) :
    PowerMapOpenAtOne Rˣ e := by
  have hsurj : ((e : F) • ContinuousLinearMap.id F R).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨(e : F)⁻¹ • y, ?_⟩
    simp [smul_smul, he]
  have hpow : Filter.map (fun x : R => x ^ e) (𝓝 (1 : R)) = 𝓝 1 := by
    simpa only [one_pow] using (hasStrictFDerivAt_pow_one (F := F) (R := R) e).map_nhds_eq_of_surj hsurj
  unfold PowerMapOpenAtOne
  apply Filter.map_injective (m := (Units.val : Rˣ → R)) Units.val_injective
  rw [Filter.map_map]
  have hcomp : (Units.val : Rˣ → R) ∘ (fun x : Rˣ => x ^ e) =
      (fun x : R => x ^ e) ∘ (Units.val : Rˣ → R) := by
    funext x
    exact Units.val_pow_eq_pow_val x e
  rw [hcomp, ← Filter.map_map, Units.isOpenEmbedding_val.map_nhds_eq]
  exact hpow

open scoped Matrix.Norms.Operator

/-- The local power-neighborhood property for general linear groups over complete
normed fields. -/
theorem powerMapOpenAtOne_generalLinear [CompleteSpace F] (r e : ℕ) (he : (e : F) ≠ 0) :
    PowerMapOpenAtOne (GeneralLinear r F) e := by
  have : CompleteSpace (Matrix (Fin r) (Fin r) F) :=
    inferInstanceAs (CompleteSpace (Fin r → Fin r → F))
  exact powerMapOpenAtOne_units (F := F) (R := Matrix (Fin r) (Fin r) F) e he

end Langlands.KazhdanPatterson
