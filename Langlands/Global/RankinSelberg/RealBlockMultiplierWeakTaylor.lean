import Langlands.Global.RankinSelberg.RealBlockMultiplierTaylorExtension
import Langlands.Representation.Archimedean.WeakTaylorAffineIntertwiner

/-! # Weak Taylor coefficients of real block multiplier families -/

noncomputable section

open Filter Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealBlockFourierFinite RealBlockFrobeniusMap RealBlockJacquet RealBlockMultiplierAnalytic
open RealKTypeCount WeakTaylorAffineIntertwiner
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

variable {n p : ℕ} {ds es : List RealBlock} {ε : ℤ} {σ : ℂ}

private def compactEval (κ : Matrix.unitaryGroup (Fin n) ℝ) : KF n es →ₗ[ℂ] ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Langlands.GeneralLinear n ℝ => ℂ)
    (Unitary.toUnits κ)).comp (KF n es).subtype

private theorem compactEval_blockFrobMap {μ : ℤ → ℂ}
    (h : IsBlockFrobData n ds es p ε σ μ) (f : KF n ds)
    (D : ℕ) (hD : ∀ j : ℤ, (D : ℤ) < |j| → ∀ g ∈ unitaryCompact ℝ n,
      blockFourierCoefficient n p j f g = 0)
    (κ : Matrix.unitaryGroup (Fin n) ℝ) :
    compactEval κ (blockFrobMap h f) = ∑ j ∈ Finset.Icc (-(D : ℤ)) D,
      ((2 * (Real.pi : ℂ))⁻¹ * blockFourierCoefficient n p j f (Unitary.toUnits κ)) * μ j := by
  change (blockFrobMap h f : Langlands.GeneralLinear n ℝ → ℂ) (Unitary.toUnits κ) = _
  rw [blockFrobMap_apply_of_mem h f κ.2,
    finsum_eq_sum_of_support_subset (s := Finset.Icc (-(D : ℤ)) D)]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro j hj
    rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le]
    by_contra hjD
    apply hj
    change μ j * blockFourierCoefficient n p j f (Unitary.toUnits κ) = 0
    rw [hD j (not_le.mp hjD) _ κ.2, mul_zero]

/-- An analytic multiplier germ on fixed compact data is weakly analytic, with
Taylor maps given by its factorial-normalized mode derivatives. -/
def RealBlockMultiplierWeakTaylorStatement : Prop :=
  ∀ (μ : ℂ → ℤ → ℂ) (T : ℂ → KF n ds →ₗ[ℂ] KF n es)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), IsBlockFrobData n ds es p ε σ (μ z)),
    (∀ᶠ z in 𝓝 (0 : ℂ), ∃ hz : IsBlockFrobData n ds es p ε σ (μ z), T z = blockFrobMap hz) →
    (∀ j, AnalyticAt ℂ (fun z => μ z j) 0) →
    (∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) ∧
      HasWeakTaylorCoefficients T (fun d => blockFrobMap (isBlockFrobData_blockMultiplierCoefficient h d))

theorem realBlockMultiplierWeakTaylor :
    RealBlockMultiplierWeakTaylorStatement (n := n) (ds := ds) (es := es)
      (p := p) (ε := ε) (σ := σ) := by
  intro μ T h hT hμ
  have hboth (f : KF n ds) (ℓ : Module.Dual ℂ (KF n es)) :
      AnalyticAt ℂ (fun z => ℓ (T z f)) 0 ∧
        ∀ d : ℕ, ℓ (blockFrobMap (isBlockFrobData_blockMultiplierCoefficient h d) f) =
          iteratedDeriv d (fun z => ℓ (T z f)) 0 / (d.factorial : ℂ) := by
    have hds : realStandardModule n ds ≤ principalSeries ℝ n (realPositionCharacter ds) :=
      fun _ hf => hf.1
    have hes : realStandardModule n es ≤ principalSeries ℝ n (realPositionCharacter es) :=
      fun _ hf => hf.1
    obtain ⟨N, hN⟩ := exists_mem_layer_degreeLE hds f
    let S := layer (realStandardModule n es) (degreeLE n N)
    let : FiniteDimensional ℂ S := finiteDimensional_layer hes (degreeLE n N)
    have hsep : ∀ s ∈ S, (∀ κ, compactEval κ s = 0) → s = 0 := by
      intro s _ hs
      apply restrict_injective hes
      rw [map_zero]
      funext κ
      exact hs κ
    obtain ⟨l, pts, a, ha⟩ := exists_sum_of_separating compactEval S hsep ℓ
    obtain ⟨D, hD⟩ := exists_bound_coe p f
    let b (i : Fin l) (j : ℤ) : ℂ :=
      (2 * (Real.pi : ℂ))⁻¹ * blockFourierCoefficient n p j f (Unitary.toUnits (pts i))
    let F (z : ℂ) : ℂ :=
      ∑ i, a i * ∑ j ∈ Finset.Icc (-(D : ℤ)) D, b i j * μ z j
    have heq : (fun z => ℓ (T z f)) =ᶠ[𝓝 0] F := by
      filter_upwards [hT] with z hz
      obtain ⟨hz, htz⟩ := hz
      rw [htz, ha _ (mem_layer_blockFrobMap hz hN)]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (a i * ·) (compactEval_blockFrobMap hz f D hD (pts i))
    have hanInner (i : Fin l) :
        AnalyticAt ℂ (fun z => ∑ j ∈ Finset.Icc (-(D : ℤ)) D, b i j * μ z j) 0 :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hμ j)
    have hanTerm (i : Fin l) :
        AnalyticAt ℂ (fun z => a i * ∑ j ∈ Finset.Icc (-(D : ℤ)) D, b i j * μ z j) 0 :=
      analyticAt_const.mul (hanInner i)
    have han : AnalyticAt ℂ F 0 :=
      Finset.analyticAt_fun_sum _ fun i _ => hanTerm i
    refine ⟨han.congr heq.symm, fun d => ?_⟩
    let hd := isBlockFrobData_blockMultiplierCoefficient h d
    change ℓ (blockFrobMap hd f) = _
    rw [heq.iteratedDeriv_eq d, ha _ (mem_layer_blockFrobMap hd hN)]
    simp_rw [compactEval_blockFrobMap hd f D hD]
    unfold F
    rw [iteratedDeriv_fun_sum (fun i _ => (hanTerm i).contDiffAt), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hanMode (j : ℤ) : AnalyticAt ℂ (fun z => b i j * μ z j) 0 :=
      analyticAt_const.mul (hμ j)
    rw [iteratedDeriv_const_mul_field, mul_div_assoc,
      iteratedDeriv_fun_sum (fun j _ => (hanMode j).contDiffAt), Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [iteratedDeriv_const_mul_field, mul_div_assoc, blockMultiplierCoefficient]
  exact ⟨fun f ℓ => (hboth f ℓ).1, fun d f ℓ => (hboth f ℓ).2 d⟩

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
