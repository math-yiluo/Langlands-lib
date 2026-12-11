import Langlands.Representation.RealReductive.CentralizerHullProof
import Langlands.Representation.RealReductive.FaceRayDirection
import Mathlib.Topology.Instances.Rat

/-! # Integral regular elements in a parabolic chamber -/

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem root_eval_integral_of_isIntegralWeight
    (H : P.splitPart) (hH : IsIntegralWeight (H : 𝔸)) (α : Module.Dual ℝ P.splitPart)
    (hα : P.rootSpace α ≠ ⊥) : ∃ k : ℤ, α H = (k : ℝ) := by
  obtain ⟨X, hX, hX₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
  have hroot := (P.mem_rootSpace.mp hX).2 H
  by_contra h
  let L : Module.End ℝ 𝔸 := LinearMap.mulLeft ℝ (H : 𝔸)
  have hLt : ⨆ n : ℤ, L.eigenspace (n : ℝ) = ⊤ := hH
  have hkill (n : ℤ) (Y : 𝔸) (hY : Y ∈ L.eigenspace (n : ℝ)) : X * Y = 0 := by
    have hne : (n : ℝ) + α H ∉ Set.range ((↑) : ℤ → ℝ) := by
      rintro ⟨k, hk⟩
      apply h
      refine ⟨k - n, ?_⟩
      rw [Int.cast_sub, hk, add_sub_cancel_left]
    have he : (H : 𝔸) * Y = (n : ℝ) • Y := Module.End.mem_eigenspace_iff.mp hY
    have hXY : X * Y ∈ L.eigenspace ((n : ℝ) + α H) := by
      apply Module.End.mem_eigenspace_iff.mpr
      change (H : 𝔸) * (X * Y) = ((n : ℝ) + α H) • (X * Y)
      calc
        _ = ((X * (H : 𝔸)) + α H • X) * Y := by rw [← mul_assoc, ← hroot, add_sub_cancel]
        _ = _ := by rw [add_mul, mul_assoc, he, mul_smul_comm, smul_mul_assoc, add_smul]
    have hd := L.eigenspaces_iSupIndep.disjoint_biSup hne
    rw [iSup_range, hLt, disjoint_top] at hd
    rwa [hd, Submodule.mem_bot] at hXY
  have htop : (⊤ : Submodule ℝ 𝔸) ≤ LinearMap.ker (LinearMap.mulLeft ℝ X) := by
    rw [← hLt]
    exact iSup_le fun n Y hY => LinearMap.mem_ker.mpr (hkill n Y hY)
  exact hX₀ (by simpa using (LinearMap.mem_ker.mp (htop (Submodule.mem_top (x := (1 : 𝔸))))))

/-- Every open positive chamber contains a regular element evaluating
integrally on every nonzero restricted root space. -/
def IntegralParabolicChamberPointStatement : Prop :=
  ∃ H ∈ P.openPositiveChamber, ∀ α : Module.Dual ℝ P.splitPart, P.rootSpace α ≠ ⊥ →
    ∃ k : ℤ, α H = (k : ℝ)

set_option maxHeartbeats 600000 in
theorem exists_integralParabolicChamberPoint : IntegralParabolicChamberPointStatement P := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  obtain ⟨d, b, hb⟩ := P.exists_integralSplitBasis
  let F (c : Fin d → ℝ) : P.splitPart := ∑ i, c i • b i
  have hF : Continuous F :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hDense : DenseRange (fun c : Fin d → ℚ => fun i => (c i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hnonempty : (F ⁻¹' P.openPositiveChamber).Nonempty :=
    ⟨fun i => b.repr P.regularElement i, by
      change (∑ i, b.repr P.regularElement i • b i) ∈ P.openPositiveChamber
      rw [b.sum_repr]
      exact fun _ hα => hα.2⟩
  obtain ⟨q, hq⟩ := hDense.exists_mem_open (P.isOpen_openPositiveChamber.preimage hF) hnonempty
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < (D : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => Rat.den_pos (q i))
  let H := (D : ℝ) • F (fun i => (q i : ℝ))
  have hH : H ∈ P.openPositiveChamber := by
    intro α hα
    rw [map_smul, smul_eq_mul]
    exact mul_pos hD (hq α hα)
  have hscale (i : Fin d) : ∃ k : ℤ, (D : ℝ) * (q i : ℝ) = (k : ℝ) := by
    obtain ⟨n, hn⟩ : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(n : ℤ) * (q i).num, ?_⟩
    have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (Rat.den_nz (q i))
    rw [hn, Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast, mul_comm _ (n : ℝ),
      mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hden]
  refine ⟨H, hH, fun α hα => ?_⟩
  choose k hk using fun i => P.root_eval_integral_of_isIntegralWeight (b i) (hb i) α hα
  choose n hn using hscale
  refine ⟨∑ i, n i * k i, ?_⟩
  change α ((D : ℝ) • ∑ i, (q i : ℝ) • b i) = _
  simp only [map_smul, smul_eq_mul, map_sum, Finset.mul_sum, ← mul_assoc, hn, hk,
    Int.cast_sum, Int.cast_mul]

end Langlands.RealReductive.ParabolicPair
