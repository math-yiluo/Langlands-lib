import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitIntegral
import Langlands.LinearAlgebra.GMFamilySpectralSlice
import Langlands.Global.AdelicInducedInnerProduct

/-! # Integration of the chamber kernels on the central slices

The central-slice change of measure and the integrated form of Lapid's Lemma 8 give
the limit in adapted spectral coordinates. The remaining volume factor is the
spectral measure in the first parameter. -/

noncomputable section

open MeasureTheory Filter Complex
open scoped RealInnerProductSpace ContDiff Topology

namespace Langlands.Global.MainTermEuclidean

open Langlands.GMFamily Langlands.Global.AdelicGroupPoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
  {n r r' m : ℕ} {W : Type*} [Fintype W]

set_option maxHeartbeats 1200000 in
/-- The integral on equal central coordinates converges to the origin values of the chamber
families. The determinants come from transport of the second spectral coordinates. -/
theorem tendsto_integratedChamberKernels (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (Ψ : (Fin n → ℝ) ≃ₗ[ℝ] a)
    (B : W → ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)))
    (A : ((Fin r → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ))
    (A' : ((Fin r' → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ))
    {ν : Measure (Fin r → ℝ)} {ν' : Measure (Fin r' → ℝ)}
    (hA : MeasurePreserving A (ν.prod (volume : Measure (Fin m → ℝ))) volume)
    (hA' : MeasurePreserving A' (ν'.prod (volume : Measure (Fin m → ℝ))) volume)
    (z : Fin m → E) (hz : Submodule.span ℝ (Set.range z) = centralSpace R)
    (hm : Module.finrank ℝ (centralSpace R) = m)
    (hx : ∀ u v s, ⟪(Ψ (A (u, v)) : E), z s⟫ = v s)
    (hx' : ∀ w u v s, ⟪(Ψ ((B w).symm (A' (u, v))) : E), z s⟫ = v s)
    (D : W → (Fin n → ℝ) → Finset E → StrongDual ℝ a → ℂ)
    (hD : ∀ w S, ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × StrongDual ℝ a => D w p.1 S p.2))
    (hDc : ∀ w S, HasCompactSupport (fun p : (Fin n → ℝ) × StrongDual ℝ a => D w p.1 S p.2))
    (hDf : ∀ w x, IsFamily R a (D w x))
    (Y : ℕ → Finset E → a) (t : ℕ → ℝ) (κ : ℝ) (ht0 : ∀ j, 0 ≤ t j)
    (ht : Tendsto t atTop atTop) (hY : ∀ j, IsPositiveOrthogonalSet R a (Y j))
    (hYt : ∀ j, ∀ S ∈ parabolics R a, ∀ v ∈ simpleRoots a S, t j ≤ ⟪v, Y j S⟫)
    (hYκ : ∀ j, ∀ S ∈ parabolics R a, ‖Y j S‖ ≤ κ * (1 + t j))
    {S₀ : Finset E} (hS₀ : S₀ ∈ parabolics R a) :
    let K := gramVolume (fun i => Ψ (Pi.single i 1)) * gramVolume z
    let δ := fun w => |LinearMap.det (B w : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|
    let ker := fun j w x Λ =>
      cM R a (fun S ξ => exp (I * (ξ (Y j S) : ℂ)) * D w x S ξ) Λ
    Tendsto (fun j : ℕ =>
      (((2 * Real.pi) ^ m / ((2 * Real.pi) ^ n * (2 * Real.pi) ^ n) : ℝ) : ℂ) *
      ∫ v, ∫ u, ∫ u', (K : ℂ) * ∑ w,
        ker j w (A (u, v)) (InnerProductSpace.toDual ℝ a
          (Ψ (A (u, v) - (B w).symm (A' (u', v))))) ∂ν' ∂ν ∂volume)
      atTop (𝓝 (∫ x, ∑ w, (δ w : ℂ) * D w x S₀ 0 ∂spectralMeasure n)) := by
  classical
  intro K δ ker
  let U := relativeSpace R a
  let N : ℂ := ((((2 * Real.pi) ^ Module.finrank ℝ U)⁻¹ : ℝ) : ℂ)
  let L (w : W) (j : ℕ) (x : Fin n → ℝ) : ℂ :=
    N * ∫ y : U, ker j w x (dualParam R a y)
  let H (j : ℕ) (x : Fin n → ℝ) : ℂ := ∑ w, (δ w : ℂ) * L w j x
  have hlim (w : W) := tendsto_integral_cM_exp hR ha
    (volume : Measure (Fin n → ℝ)) (D w) (hD w) (hDc w) (fun x => (hDf w x).2)
    Y t κ ht0 ht hY hYt hYκ hS₀
  have hL (w : W) (j : ℕ) : Integrable (L w j) := (hlim w).1 j
  have hlimL (w : W) :
      Tendsto (fun j => ∫ x, L w j x) atTop (𝓝 (∫ x, D w x S₀ 0)) := (hlim w).2
  have hH (j : ℕ) : Integrable (H j) :=
    integrable_finsetSum _ fun w _ => (hL w j).const_mul _
  have hD₀ (w : W) : Integrable (fun x => D w x S₀ 0) := by
    apply ((hD w S₀).continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    obtain ⟨C, hC, hc⟩ := exists_compact_iff_hasCompactSupport.mpr (hDc w S₀)
    refine exists_compact_iff_hasCompactSupport.mp ⟨Prod.fst '' C, hC.image continuous_fst, ?_⟩
    intro x hx
    exact hc (x, 0) fun hp => hx ⟨(x, 0), hp, rfl⟩
  have hlimit :
      Tendsto (fun j => ∫ x, H j x) atTop (𝓝 (∫ x, ∑ w, (δ w : ℂ) * D w x S₀ 0)) := by
    have hleft (j : ℕ) : (∫ x, H j x) = ∑ w, (δ w : ℂ) * ∫ x, L w j x := by
      rw [show H j = (fun x => ∑ w, (δ w : ℂ) * L w j x) from rfl,
        integral_finsetSum _ (fun w _ => (hL w j).const_mul _)]
      simp only [integral_const_mul]
    simp_rw [hleft, integral_finsetSum _ (fun w _ => (hD₀ w).const_mul (δ w : ℂ)),
      integral_const_mul]
    exact tendsto_finsetSum _ fun w _ => tendsto_const_nhds.mul (hlimL w)
  let f (j : ℕ) (w : W) (u : Fin r → ℝ) (v : Fin m → ℝ) (u' : Fin r' → ℝ) : ℂ :=
    ker j w (A (u, v)) (InnerProductSpace.toDual ℝ a
      (Ψ (A (u, v) - (B w).symm (A' (u', v)))))
  have hslice (j : ℕ) (w : W) (u : Fin r → ℝ) (v : Fin m → ℝ) :
      Integrable (f j w u v) ν' ∧
        (∫ u', (K : ℂ) * f j w u v u' ∂ν') =
          (δ w : ℂ) * ∫ y : U, ker j w (A (u, v)) (dualParam R a y) := by
    let x := A (u, v)
    let d (S : Finset E) : SchwartzMap (StrongDual ℝ a) ℂ :=
      Langlands.Analysis.sectionSchwartz (hD w S) (hDc w S) x
    have hd : IsFamily R a (fun S Λ => d S Λ) := hDf w x
    have hg : Integrable (fun y : U => ker j w x (dualParam R a y)) :=
      integrable_cM_exp hR ha d hd (hY j)
    obtain ⟨g, -, hgparam, hgint⟩ := exists_fixedCentralSlice Ψ (B w) A' hA' z hz
      (centralSpace_le_of_isLeviSpace ha) hm (hx' w) x v (hx u v)
    have hfg : f j w u v = (fun y => ker j w x (dualParam R a y)) ∘ g :=
      funext fun u' => congrArg (ker j w x) (hgparam u').symm
    rw [hfg]
    exact hgint _ hg
  have hsum (j : ℕ) (u : Fin r → ℝ) (v : Fin m → ℝ) :
      N * (∫ u', (K : ℂ) * ∑ w, f j w u v u' ∂ν') = H j (A (u, v)) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun w _ => ((hslice j w u v).1).const_mul (K : ℂ),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(hslice j w u v).2]
    change N * _ = (δ w : ℂ) * (N * _)
    rw [mul_left_comm]
  have hν : SFinite ν := by
    obtain ⟨c, -, rfl⟩ := exists_eq_smul_volume_of_measurePreserving A hA
    infer_instance
  have houter (j : ℕ) :
      (∫ v, ∫ u, H j (A (u, v)) ∂ν ∂(volume : Measure (Fin m → ℝ))) = ∫ x, H j x := by
    have h := hA.integrable_comp_of_integrable (hH j)
    calc
      _ = ∫ p, (H j ∘ A) p ∂ν.prod volume := (integral_prod_symm _ h).symm
      _ = _ := hA.integral_comp A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding _
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  let s := (ENNReal.ofReal p)⁻¹ ^ n
  have hn : m + Module.finrank ℝ U = n := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal (centralSpace_le_of_isLeviSpace ha)
    rw [hm, inf_comm] at h
    have hd : Module.finrank ℝ a = n := by
      simpa only [Module.finrank_fin_fun] using Ψ.finrank_eq.symm
    exact h.trans hd
  have hnorm : ((p ^ m / (p ^ n * p ^ n) : ℝ) : ℂ) = (s.toReal : ℂ) * N := by
    change _ = (s.toReal : ℂ) * ((((p ^ Module.finrank ℝ U)⁻¹ : ℝ) : ℂ))
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    simp only [s, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
      inv_pow, ← mul_inv, ← pow_add]
    rw [show n + n = m + (n + Module.finrank ℝ U) by omega, pow_add p m]
    field_simp
  have hvalue (j : ℕ) :
      ((p ^ m / (p ^ n * p ^ n) : ℝ) : ℂ) *
        (∫ v, ∫ u, ∫ u', (K : ℂ) * ∑ w, f j w u v u' ∂ν' ∂ν ∂volume) =
        (s.toReal : ℂ) * ∫ x, H j x := by
    rw [hnorm, mul_assoc, ← houter j]
    congr 1
    simp_rw [← hsum, integral_const_mul]
  change Tendsto (fun j => ((p ^ m / (p ^ n * p ^ n) : ℝ) : ℂ) *
      ∫ v, ∫ u, ∫ u', (K : ℂ) * ∑ w, f j w u v u' ∂ν' ∂ν ∂volume)
    atTop (𝓝 (∫ x, ∑ w, (δ w : ℂ) * D w x S₀ 0 ∂s • volume))
  simp_rw [hvalue, integral_smul_measure, Complex.real_smul]
  exact tendsto_const_nhds.mul hlimit

end Langlands.Global.MainTermEuclidean
