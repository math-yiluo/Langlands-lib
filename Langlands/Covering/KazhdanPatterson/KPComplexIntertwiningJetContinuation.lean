import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningJetComposition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Complex intertwining continuation on compact right-variable jets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open Set TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.GeneralLinear
open scoped ComplexConjugate ContDiff Distributions Manifold Matrix Matrix.Norms.Operator

universe u

local notation "Angles" => ℝ × ℝ
local notation "Mat[" r "]" => Matrix (Fin r) (Fin r) ℂ

private theorem angleBlock_mem_unitary {r : ℕ} {i j : Fin r} (hij : j.val = i.val + 1)
    (a : Angles) : kpComplexIntertwiningAngleBlock hij a ∈ unitaryCompact ℂ r := by
  apply ComplexBlock.block_mem_unitaryCompact
  rw [mem_unitaryCompact_iff]
  let y := Real.sin a.1 • polarPhase 1 a.2
  let c : ℂ := Real.cos a.1
  have hy : Complex.normSq y = Real.sin a.1 ^ 2 := by
    have hphase : ‖polarPhase 1 a.2‖ = 1 := by
      simp [polarPhase, Complex.norm_exp, Complex.mul_re]
    rw [Complex.normSq_eq_norm_sq, norm_smul, hphase, mul_one, Real.norm_eq_abs, sq_abs]
  have hdiag : c * c + y * conj y = 1 := by
    rw [Complex.mul_conj, hy, ← pow_two]
    change ((Real.cos a.1 : ℝ) : ℂ) ^ 2 + ((Real.sin a.1 ^ 2 : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hdiag' : y * conj y + c * c = 1 := (add_comm _ _).trans hdiag
  have hc : conj c = c := Complex.conj_ofReal _
  change star (!![c, -y; conj y, c] : Mat[2]) * !![c, -y; conj y, c] = 1
  ext b d
  fin_cases b <;> fin_cases d <;>
    simp [Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two, hc, mul_comm, hdiag, hdiag']

private theorem contDiff_angleBlock_val {r : ℕ} {i j : Fin r} (hij : j.val = i.val + 1) :
    ContDiff ℝ ∞ (fun a : Angles => (kpComplexIntertwiningAngleBlock hij a).val) := by
  have hval : ContMDiff (matrixModel ℂ 2) 𝓘(ℝ, Mat[2]) ∞
      (Units.val : GeneralLinear 2 ℂ → Mat[2]) := Units.contMDiff_val
  have h : ContDiff ℝ ∞ (fun a : Angles => (complexDiskAngleCompact a).val) :=
    (hval.comp kpComplexDiskAngleChart.1).contDiff
  exact (ComplexBlock.contDiff_blockMat i.val (by omega)).comp h

private theorem contDiff_anglePhase {r : ℕ} (k : Fin r → ℤ) (i j : Fin r) :
    ContDiff ℝ ∞ (kpComplexIntertwiningAnglePhase k i j) := by
  unfold kpComplexIntertwiningAnglePhase polarPhase
  exact contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp

private theorem exists_angleCutoff :
    ∃ (Ka : Compacts Angles) (χ : Angles → ℂ),
      ContDiff ℝ ∞ χ ∧ (∀ a ∉ Ka, χ a = 0) ∧
        ∀ a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi, χ a = 1 := by
  let R : Set Angles := Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ρ, hρ⟩ := hR.isBounded.subset_ball (0 : Angles)
  obtain ⟨f, hf, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) Metric.isOpen_ball hR.isClosed hρ
  refine ⟨⟨Metric.closedBall 0 ρ, isCompact_closedBall _ _⟩, fun a => (f a : ℂ),
    Complex.ofRealCLM.contDiff.comp hf, ?_, ?_⟩
  · intro a ha
    have hfa : f a = 0 := by
      by_contra hne
      apply ha (Metric.ball_subset_closedBall _)
      rw [← hsupport]
      exact hne
    simp [hfa]
  · intro a ha
    simp [(hone a).mp ha]

/-- A fixed smooth compact-picture profile with compact support in the right variables
admits holomorphic finite-jet continuation for every permutation. -/
def KPComplexIntertwiningJetContinuationStatement : Prop :=
  ∀ (n r : ℕ) (_ : 0 < n) (w : Equiv.Perm (Fin r)) (k : Fin r → ℤ)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Kx : Compacts X) (q : ℕ)
    (F : (Fin r → ℂ) → X → GeneralLinear r ℂ → ℂ) (A : X × Mat[r] → ℂ),
    (∀ s x, F s x ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) →
    ContDiff ℝ ∞ A → (∀ p : X × Mat[r], p.1 ∉ Kx → A p = 0) →
    (∀ s x κ, κ ∈ unitaryCompact ℂ r → F s x κ = A (x, κ.val)) →
    HasKPComplexIntertwiningJetContinuation n w k Kx q F

theorem kpComplexIntertwiningJetContinuation : KPComplexIntertwiningJetContinuationStatement.{u} := by
  classical
  intro n r hn
  suffices h : ∀ l (w : Equiv.Perm (Fin r)), permutationInversionCount r w = l →
      ∀ (k : Fin r → ℤ) (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (Kx : Compacts X) (q : ℕ)
        (F : (Fin r → ℂ) → X → GeneralLinear r ℂ → ℂ) (A : X × Mat[r] → ℂ),
        (∀ s x, F s x ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) →
        ContDiff ℝ ∞ A → (∀ p : X × Mat[r], p.1 ∉ Kx → A p = 0) →
        (∀ s x κ, κ ∈ unitaryCompact ℂ r → F s x κ = A (x, κ.val)) →
        HasKPComplexIntertwiningJetContinuation n w k Kx q F from fun w => h _ w rfl
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro w hw k X _ _ Kx q F A hF hA hsupp hprofile
  by_cases hone : w = 1
  · subst w
    let f : 𝓓^{(q : ℕ∞)}_{Kx}(X, ℂ) :=
      ⟨fun x => A (x, 1),
        (hA.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top),
        fun x hx => hsupp (x, 1) hx⟩
    refine ⟨fun _ => compactTestJet Kx q f, differentiableOn_const _, fun s _ x => ?_⟩
    rw [compactTestJetEval_apply, kpComplexIntertwiningGammaProduct_one, one_mul,
      kpComplexIntertwiningIntegral_one, hprofile s x 1 (one_mem _)]
    rfl
  obtain ⟨i, j, hij, v, rfl, hlt, hadd⟩ := exists_simpleReflection_mul hone
  obtain ⟨Ka, χ, hχD, hχ0, hχ1⟩ := exists_angleCutoff
  let k' := k ∘ v.symm
  let F' := kpComplexIntertwiningAngleFamily hij k' χ F
  let A' (p : (Angles × X) × Mat[r]) :=
    (χ p.1.1 * kpComplexIntertwiningAnglePhase k' i j p.1.1) *
      A (p.1.2, p.2 * (kpComplexIntertwiningAngleBlock hij p.1.1).val)
  have hF' s p : F' s p ∈ principalSeries ℂ r (kpComplexCharacterFamily k s) :=
    Submodule.smul_mem _ _
      (rightTranslation_mem_principalSeries _ (hF s p.2) (kpComplexIntertwiningAngleBlock hij p.1))
  have hA' : ContDiff ℝ ∞ A' := by
    have ha : ContDiff ℝ ∞ (fun p : (Angles × X) × Mat[r] => p.1.1) := contDiff_fst.fst
    have hx : ContDiff ℝ ∞ (fun p : (Angles × X) × Mat[r] => p.1.2) := contDiff_fst.snd
    exact ((hχD.comp ha).mul ((contDiff_anglePhase k' i j).comp ha)).mul
      (hA.comp (hx.prodMk (contDiff_snd.mul ((contDiff_angleBlock_val hij).comp ha))))
  have hsupport' (p : (Angles × X) × Mat[r]) (hp : p.1 ∉ Ka ×ˢ Kx) : A' p = 0 := by
    by_cases ha : p.1.1 ∈ Ka
    · have hx : p.1.2 ∉ Kx := fun hx => hp ⟨ha, hx⟩
      simp only [A', hsupp (p.1.2, p.2 * (kpComplexIntertwiningAngleBlock hij p.1.1).val) hx,
        mul_zero]
    · simp only [A', hχ0 _ ha, zero_mul]
  have hprofile' s p κ (hκ : κ ∈ unitaryCompact ℂ r) : F' s p κ = A' (p, κ.val) := by
    have hκ' := (unitaryCompact ℂ r).mul_mem hκ (angleBlock_mem_unitary hij p.1)
    change _ * F s p.2 (κ * kpComplexIntertwiningAngleBlock hij p.1) = _
    rw [hprofile _ _ _ hκ']
    rfl
  exact kpComplexIntertwiningJetStep n r hn v k hij hadd Ka Kx q χ hχ1 F hF
    (ih _ (hw ▸ hlt) v rfl k (Angles × X) (Ka ×ˢ Kx) (3 + q) F' A' hF' hA' hsupport' hprofile')

end Langlands.KazhdanPatterson
