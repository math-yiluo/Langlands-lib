import Langlands.Global.EisensteinEvaluationMatrix
import Langlands.Representation.RealReductive.CartanSplitLocalCoordinates
import Langlands.Representation.RealReductive.ChamberExpansionDifferentiability
import Langlands.Representation.RealReductive.CompactTranslateSpherical
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Differentiability from compact and split directions on the zero Levi -/

set_option autoImplicit false

noncomputable section

open Filter Module
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

variable (P : ParabolicPair R)

/-- Equivariance of a map on the ambient compact translate space for the two
compact actions of the zero Levi. -/
def IsZeroLeviCompactEquivariant {f : G → ℂ}
    (L : compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) : Prop :=
  ∀ (k₁ k₂ : P.zeroLevi.maximalCompact) w,
    L (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) w) =
      biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (L w)

variable {P}

/-- A compact-equivariant map from the compact translate space of a smooth function
to functions on the zero Levi has continuously differentiable images at open split
points if the restrictions of its images to the open split chamber are continuously
differentiable. -/
def ZeroLeviCompactSplitCOneStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ZeroLeviLieAlgebraStatement.{u, v} →
  ∀ (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi), Q.IsMinimal →
    ∀ (f : G → ℂ), IsKBifiniteFunction R f →
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f →
      ∀ L : compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ),
        P.IsZeroLeviCompactEquivariant L →
        (∀ w, ContDiffOn ℝ 1 (fun H => L w (Q.splitPartExp H : P.zeroLeviSubgroup))
          Q.openPositiveChamber) →
        ∀ w H, H ∈ Q.openPositiveChamber →
          ContDiffAt ℝ 1 (fun X : P.zeroLevi.lieAlgebra =>
            L w ((Q.splitPartExp H : P.zeroLeviSubgroup) * P.zeroLevi.exp X)) 0

section

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

set_option maxHeartbeats 600000 in
private theorem exists_zeroLeviLocalCompactTranslateExpansion
    (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (Q : ParabolicPair P.zeroLevi) (hmin : Q.IsMinimal)
    (f : G → ℂ) (hK : IsKBifiniteFunction R f)
    (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
    (w : compactTranslateSpace R f) (H : Q.splitPart) (hH : H ∈ Q.openPositiveChamber) :
    let V := compactTranslateSpace R f
    let ι := Fin (finrank ℂ V)
    ∃ (b : P.zeroLevi.lieAlgebra → Q.splitPart) (a : ι → P.zeroLevi.lieAlgebra → ℂ)
      (v : ι → V), ContDiffAt ℝ 1 b 0 ∧ b 0 = 0 ∧ (∀ i, ContDiffAt ℝ 1 (a i) 0) ∧
      ∀ (L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)), P.IsZeroLeviCompactEquivariant L →
        (fun X => L w ((Q.splitPartExp H : P.zeroLeviSubgroup) * P.zeroLevi.exp X)) =ᶠ[𝓝 0]
          (fun X => ∑ i, a i X * L (v i) (Q.splitPartExp (H + b X) : P.zeroLeviSubgroup)) := by
  classical
  let _ := R.lieGroup ∞
  let V := compactTranslateSpace R f
  let _ : FiniteDimensional ℂ V := hK
  obtain ⟨pts, e, he⟩ := Langlands.Global.EisensteinJet.exists_evaluationEquiv
    V.subtype (Submodule.injective_subtype V)
  let ι := Fin (finrank ℂ V)
  let v (i : ι) : V := e.symm (Pi.single i 1)
  obtain ⟨l, r, b, hl, hr, hb, hl0, hr0, hb0, hfactor⟩ :=
    cartanSplitLocalCoordinates Q hmin H (fun α hα => (hH α hα).ne')
  let k (Y : P.zeroLevi.realKAlgebra) : P.zeroLevi.maximalCompact :=
    ⟨P.zeroLevi.exp Y, P.zeroLevi.exp_mem_maximalCompact Y.property⟩
  let u (X : P.zeroLevi.lieAlgebra) : V :=
    compactTranslateRepresentation f
      (P.zeroLeviCompactMap (k (l X))⁻¹, P.zeroLeviCompactMap (k (r X))) w
  let a (i : ι) (X : P.zeroLevi.lieAlgebra) := e (u X) i
  have ha (i : ι) : ContDiffAt ℝ 1 (a i) 0 := by
    let M : P.zeroLevi.realKAlgebra →ₗ[ℝ] R.lieAlgebra :=
      (P.zeroLeviLieMap hz).toLinearMap.comp P.zeroLevi.realKAlgebra.toSubmodule.subtype
    have hExp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp := by
      let _ := moduleNormedRing_completeSpace 𝔸
      let _ := R.rangeChartedSpace
      exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
    have hl' : ContMDiffAt 𝓘(ℝ, P.zeroLevi.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) 1
        (fun X => R.exp (M (l X))) 0 :=
      (hExp.of_le (by simp)).contMDiffAt.comp 0
        ((M.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hl.contDiffAt).contMDiffAt)
    have hr' : ContMDiffAt 𝓘(ℝ, P.zeroLevi.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) 1
        (fun X => R.exp (M (r X))) 0 :=
      (hExp.of_le (by simp)).contMDiffAt.comp 0
        ((M.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hr.contDiffAt).contMDiffAt)
    have hw := (contMDiff_of_mem_compactTranslateSpace f hf w.property).of_le (show 1 ≤ ∞ by simp)
    have hval : a i = fun X => (w : G → ℂ) (R.exp (M (l X)) * pts i * R.exp (M (r X))) := by
      funext X
      dsimp only [a]
      rw [he]
      change (u X : G → ℂ) (pts i) = _
      dsimp only [u]
      rw [compactTranslateRepresentation_apply]
      simp only [map_inv, Subgroup.coe_inv, inv_inv, M, LinearMap.comp_apply,
        LieHom.coe_toLinearMap, exp_zeroLeviLieMap]
      rfl
    rw [hval]
    exact (hw.contMDiffAt.comp 0 ((hl'.mul contMDiffAt_const).mul hr')).contDiffAt
  have hv (X : P.zeroLevi.lieAlgebra) : u X = ∑ i, a i X • v i := by
    apply e.injective
    change e (u X) = e.toLinearMap (∑ i, a i X • v i)
    rw [map_sum]
    simp only [map_smul, LinearEquiv.coe_coe, v, LinearEquiv.apply_symm_apply]
    simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using ((Pi.basisFun ℂ ι).sum_repr (e (u X))).symm
  refine ⟨b, a, v, hb.contDiffAt, hb0, ha, fun L hequiv => ?_⟩
  have hvalue (X : P.zeroLevi.lieAlgebra) :
      L (u X) (Q.splitPartExp (H + b X) : P.zeroLeviSubgroup) =
        ∑ i, a i X * L (v i) (Q.splitPartExp (H + b X) : P.zeroLeviSubgroup) := by
    rw [hv X, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hfactor] with X hX
  rw [hX, ← hvalue]
  unfold IsZeroLeviCompactEquivariant at hequiv
  simp only [u, hequiv, inv_inv, Subgroup.coe_inv, biTranslate_apply, k]

end

theorem zeroLeviCompactSplitCOne : ZeroLeviCompactSplitCOneStatement (R := R) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  intro hz P Q hmin f hK hf L hequiv hsplit w H hH
  obtain ⟨b, a, v, hb, hb0, ha, hlocal⟩ :=
    exists_zeroLeviLocalCompactTranslateExpansion hz Q hmin f hK hf w H hH
  have hprod (i : Fin (finrank ℂ (compactTranslateSpace R f))) : ContDiffAt ℝ 1
      (fun X => a i X * L (v i) (Q.splitPartExp (H + b X) : P.zeroLeviSubgroup)) 0 := by
    apply (ha i).mul
    have h := (hsplit (v i)).contDiffAt (Q.isOpen_openPositiveChamber.mem_nhds hH)
    have hB : ContDiffAt ℝ 1 (fun X => H + b X) 0 := contDiffAt_const.add hb
    rw [← show H + b 0 = H by simp [hb0]] at h
    exact h.comp (g := fun T : Q.splitPart => L (v i) (Q.splitPartExp T : P.zeroLeviSubgroup))
      0 hB
  have hs : ContDiffAt ℝ 1 (fun X => ∑ i,
      a i X * L (v i) (Q.splitPartExp (H + b X) : P.zeroLeviSubgroup)) 0 :=
    ContDiffAt.sum fun i _ => hprod i
  exact hs.congr_of_eventuallyEq (hlocal L hequiv)

/-- Convergence of values and split derivatives transfers to convergence of
directional derivatives in exponential coordinates at an open split point. -/
def ZeroLeviCompactSplitDerivativeLimitStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ZeroLeviLieAlgebraStatement.{u, v} →
  ∀ (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi), Q.IsMinimal →
    ∀ (f : G → ℂ), IsKBifiniteFunction R f →
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f →
      let V := compactTranslateSpace R f
      ∀ (L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ))
        (A : ℝ → V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)),
        P.IsZeroLeviCompactEquivariant L → (∀ t, P.IsZeroLeviCompactEquivariant (A t)) →
        ∀ (H : Q.splitPart), H ∈ Q.openPositiveChamber →
          let splitValue (B : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (w : V) (T : Q.splitPart) :=
            B w (Q.splitPartExp T : P.zeroLeviSubgroup)
          (∀ w, DifferentiableAt ℝ (splitValue L w) H) →
          (∀ t w, DifferentiableAt ℝ (splitValue (A t) w) H) →
          (∀ w, Tendsto (fun t => splitValue (A t) w H) atTop (𝓝 (splitValue L w H))) →
          (∀ w Y, Tendsto (fun t => fderiv ℝ (splitValue (A t) w) H Y) atTop
            (𝓝 (fderiv ℝ (splitValue L w) H Y))) →
          ∀ w (X : P.zeroLevi.lieAlgebra),
            let value (B : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (Z : P.zeroLevi.lieAlgebra) :=
              B w ((Q.splitPartExp H : P.zeroLeviSubgroup) * P.zeroLevi.exp Z)
            Tendsto (fun t => fderiv ℝ (value (A t)) 0 X) atTop
              (𝓝 (fderiv ℝ (value L) 0 X))

set_option maxHeartbeats 600000 in
theorem zeroLeviCompactSplitDerivativeLimit :
    ZeroLeviCompactSplitDerivativeLimitStatement (R := R) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  intro hz P Q hmin f hK hf V L A hL hA H hH splitValue hdiffL hdiffA hvalue hderiv w X value
  obtain ⟨b, a, v, hb, hb0, ha, hlocal⟩ :=
    exists_zeroLeviLocalCompactTranslateExpansion hz Q hmin f hK hf w H hH
  have htrans : HasFDerivAt (fun Z => H + b Z) (fderiv ℝ b 0) 0 :=
    hb.differentiableAt_one.hasFDerivAt.const_add H
  have hformula (B : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (hB : P.IsZeroLeviCompactEquivariant B)
      (hdiff : ∀ w', DifferentiableAt ℝ (splitValue B w') H) :
      fderiv ℝ (value B) 0 X = ∑ i,
        (a i 0 * fderiv ℝ (splitValue B (v i)) H (fderiv ℝ b 0 X) +
          splitValue B (v i) H * fderiv ℝ (a i) 0 X) := by
    have hc (i : Fin (finrank ℂ V)) : HasFDerivAt (splitValue B (v i))
        (fderiv ℝ (splitValue B (v i)) H) (H + b 0) := by
      simpa only [hb0, add_zero] using (hdiff (v i)).hasFDerivAt
    have hp (i : Fin (finrank ℂ V)) := (ha i).differentiableAt_one.hasFDerivAt.mul
      ((hc i).comp 0 htrans)
    have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ => hp i
    have heq : value B =ᶠ[𝓝 0] ∑ i, a i * (splitValue B (v i) ∘ fun Z => H + b Z) := by
      filter_upwards [hlocal B hB] with Z hZ
      simpa only [Finset.sum_apply, Pi.mul_apply, Function.comp_apply] using hZ
    rw [(hs.congr_of_eventuallyEq heq).fderiv]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, hb0, add_zero, smul_eq_mul]
    rfl
  have hall (t : ℝ) := hformula (A t) (hA t) (hdiffA t)
  simp_rw [hall, hformula L hL hdiffL]
  exact tendsto_finsetSum Finset.univ fun i _ =>
    ((hderiv (v i) (fderiv ℝ b 0 X)).const_mul (a i 0)).add
      ((hvalue (v i)).mul_const (fderiv ℝ (a i) 0 X))

end Langlands.RealReductive.ParabolicPair
