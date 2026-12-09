import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # The lowering operator at negative weights -/

open Function LieModule Module

set_option autoImplicit false

namespace Langlands.Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Every vector lies in a finite-dimensional invariant subspace of the
endomorphism, and every eigenvalue has negative real part. -/
def HasLocallyFiniteNegativeSpectrum (H : End ℂ V) : Prop :=
  (∀ v : V, ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ v ∈ W ∧
    ∀ x ∈ W, H x ∈ W) ∧
  ∀ c : ℂ, H.HasEigenvalue c → c.re < 0

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRingModule L V] [LieModule ℂ L V]
  {h e f : L}

private theorem lie_f_ne_zero_of_lie_h_eq_smul
    (t : IsSl2Triple h e f) (hneg : ∀ c : ℂ, (toEnd ℂ L V h).HasEigenvalue c → c.re < 0)
    {v : V} {c : ℂ} (hv : v ≠ 0) (hhv : ⁅h, v⁆ = c • v) : ⁅f, v⁆ ≠ 0 := by
  intro hfv
  let w (n : ℕ) := (toEnd ℂ L V e ^ n) v
  have hw (n : ℕ) : (toEnd ℂ L V h).HasEigenvector (c + 2 * n) (w n) ↔ w n ≠ 0 :=
    Module.End.hasEigenvector_iff.trans
      (and_iff_right (Module.End.mem_eigenspace_iff.mpr (t.lie_h_pow_toEnd_e hhv n)))
  have hweightReal (n : ℕ) : (c + 2 * (n : ℂ)).re = c.re + 2 * (n : ℝ) := by
    norm_num [Complex.add_re, Complex.mul_re]
  obtain ⟨N, hN⟩ := exists_nat_gt (-c.re)
  have hNzero : w N = 0 := by
    by_contra hn
    have h := hneg _ (Module.End.hasEigenvalue_of_hasEigenvector ((hw N).mpr hn))
    rw [hweightReal] at h
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨n, hn, hnnext⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n ↦ w n = 0)
    (show w 0 ≠ 0 by simpa [w] using hv) ⟨N, hNzero⟩
  let p : IsSl2Triple.HasPrimitiveVectorWith t.symm v (-c) :=
    ⟨hv, by rw [neg_lie, hhv, neg_smul], hfv⟩
  have hzero := p.lie_e_pow_succ_toEnd_f n
  change ⁅f, w (n + 1)⁆ = ((n + 1) * (-c - n) : ℂ) • w n at hzero
  rw [hnnext, lie_zero, eq_comm, smul_eq_zero_iff_left hn, mul_eq_zero, sub_eq_zero] at hzero
  have hc : -c = (n : ℂ) := hzero.resolve_left (Nat.cast_add_one_ne_zero n)
  have hre : -c.re = (n : ℝ) := by simpa using congrArg Complex.re hc
  have h := hneg _ (Module.End.hasEigenvalue_of_hasEigenvector ((hw n).mpr hn))
  rw [hweightReal] at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For a locally finite Cartan action with negative spectrum, the lowering
operator of the triple is injective. -/
theorem sl2_lowering_injective (t : IsSl2Triple h e f)
    (hH : HasLocallyFiniteNegativeSpectrum (toEnd ℂ L V h)) :
    Injective (toEnd ℂ L V f) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  by_contra hv₀
  obtain ⟨W, hWfin, hvW, hW⟩ := hH.1 v
  let K := W ⊓ LinearMap.ker (toEnd ℂ L V f)
  have hvK : v ∈ K := ⟨hvW, hv⟩
  have hKne : K ≠ ⊥ := fun hK ↦ hv₀ ((Submodule.mem_bot ℂ).mp (hK ▸ hvK))
  let : FiniteDimensional ℂ W := hWfin
  let : FiniteDimensional ℂ K := Submodule.finiteDimensional_of_le
    (inf_le_left : K ≤ W)
  let : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hKne
  have hfK (x : V) (hx : x ∈ K) : ⁅f, x⁆ = 0 := LinearMap.mem_ker.mp hx.2
  have hK : ∀ x ∈ K, (toEnd ℂ L V h) x ∈ K := by
    intro x hx
    refine ⟨hW x hx.1, ?_⟩
    change ⁅f, ⁅h, x⁆⁆ = 0
    have hfh : ⁅f, h⁆ = 2 • f := by rw [← lie_skew f h, t.lie_h_f_nsmul, neg_neg]
    rw [leibniz_lie, hfh, two_nsmul, add_lie, hfK x hx, lie_zero, add_zero, add_zero]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((toEnd ℂ L V h).restrict hK)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  exact lie_f_ne_zero_of_lie_h_eq_smul t hH.2 (fun hz ↦ hx.2 (Subtype.ext hz))
    (congrArg Subtype.val hx.apply_eq_smul) (hfK x x.property)

end Langlands.Algebra
