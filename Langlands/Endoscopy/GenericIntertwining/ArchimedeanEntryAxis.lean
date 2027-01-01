import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryWeights
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInnerFlag

/-! # Split argument of a complete linear flag at a matrix entry -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Langlands.GeneralLinear
  Langlands.NormalizedIntertwining.Archimedean SmoothModel SelfDualBlocks Module
open private SplitBlock.diag_real from Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight

variable {n : ℕ} {K : Type} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hu : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar)
  (h : ∀ p : Equiv.Perm (Fin n), Transports P.pair.leviSubgroup P.pair.leviSubgroup (titsLift K p))
  {i j : Fin n} {H : P.pair.splitPart}

include hu h in
private theorem swap_axis (ha : RayAxis P.pair (P.entryRay i j) H) (k : Fin n) :
    H.val (Equiv.swap i j k) (Equiv.swap i j k) = -H.val k k := by
  let w := WeylLift.ofLevi (h (Equiv.swap i j))
  obtain ⟨c,hc⟩ := ha.trace
  have he : w.split.symm.dualMap (c • P.entryRay i j) = -(c • P.entryRay i j) := by
    ext X
    obtain ⟨Y,rfl⟩ := w.split.surjective X
    rw [LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply]
    simp only [entryRay,ParabolicPair.rootRay,LinearMap.neg_apply,LinearMap.smul_apply,
      smul_eq_mul,entryWeight_apply,w,P.tits_diagonal hu h,Equiv.swap_apply_left,
      Equiv.swap_apply_right,← neg_sub (Y.val i i),map_neg,mul_neg,neg_neg]
  have he' := w.traceDual_split hc
  rw [he] at he'
  have ht := hc.scale_form (-1)
  have hn : (-1 : ℝ) • (c • P.entryRay i j) = -(c • P.entryRay i j) := by
    ext X
    rw [LinearMap.smul_apply,smul_eq_mul,neg_one_mul,LinearMap.neg_apply]
  rw [hn,neg_one_smul] at ht
  rw [← P.tits_diagonal hu h]
  change (w.split H).val k k = _
  rw [he'.unique ht]
  rfl

include hu hd h in
/-- The field degree times the normalized trace axis is the usual infinitesimal coroot. -/
theorem entry_axis (hij : i ≠ j) (ha : RayAxis P.pair (P.entryRay i j) H) :
    (finrank ℝ K : ℝ) • H.val = LinearSL2.axis K i j := by
  have hs (k) := congrArg RCLike.re (P.swap_axis hu h ha k)
  have hj := hs i
  rw [Equiv.swap_apply_left,map_neg] at hj
  have hv := ha.value
  rw [P.entry_raySum hu hd (P.glDirections hu hd h) (fun _ _ => rfl) hij,
    LinearMap.smul_apply,smul_eq_mul,entryWeight_apply,map_sub,hj] at hv
  have hi : (finrank ℝ K : ℝ) * RCLike.re (H.val i i) = 1 := by linarith
  have diag := (P.scalar_of_injective completeLabel_strictMono.injective _ H.property).1
  ext k l
  by_cases e : k = l
  · subst l
    rw [Matrix.smul_apply,LinearSL2.axis,Matrix.diagonal_apply_eq,
      ← SplitBlock.diag_real (P := P) hd H k,RCLike.real_smul_eq_coe_mul,
      ← RCLike.ofReal_mul,RCLike.algebraMap_eq_ofReal]
    apply congrArg (RCLike.ofReal : ℝ → K)
    by_cases hki : k = i
    · subst k; simpa [LinearSL2.order] using hi
    by_cases hkj : k = j
    · subst k; simp [LinearSL2.order,hij.symm,hj,hi]
    have he := hs k
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj,map_neg] at he
    have hk : RCLike.re (H.val k k) = 0 := by linarith
    simp [LinearSL2.order,hki,hkj,hk]
  · rw [Matrix.smul_apply,diag e,smul_zero,LinearSL2.axis,Matrix.diagonal_apply_ne _ e]

/-- Diagonal exponents in the normalized absolute value of the coefficient field. -/
def entryParameter (u : Fin n → ℂ) : P.pair.ComplexDual :=
  (show P.pair.splitPart →ₗ[ℝ] ℂ from
    ∑ k, u k • (Complex.ofRealCLM.toLinearMap.comp (RCLike.reLm.comp
      ((Matrix.entryLinearMap ℝ K k k).comp ((finrank ℝ K : ℝ) • P.pair.splitPart.subtype)))))

theorem entryParameter_apply (u : Fin n → ℂ) (X : P.pair.splitPart) :
    P.entryParameter u X = ∑ k, u k * (RCLike.re (((finrank ℝ K : ℝ) • X.val) k k) : ℂ) := by
  unfold entryParameter
  erw [LinearMap.sum_apply]
  rfl

include hu hd h in
theorem entryParameter_axis {D : RootSpectrum P.pair} {a : ℝˣ}
    {σ : HilbertRepresentation P.pair.zeroLeviSubgroup} (d : D.Detected σ a)
    (u : Fin n → ℂ) (hij : i ≠ j) :
    P.entryParameter u (D.axis (P.entryRay i j)) = u i - u j := by
  have hr : P.entryRay i j ∈ P.pair.rootDirections.roots :=
    ⟨_,P.entryWeight_root hd (ArchimedeanGLFactor.mem_glLie _ hu) hij,rfl⟩
  obtain ⟨_,p,_⟩ := d _ hr
  rw [entryParameter_apply,P.entry_axis hu hd h hij p.axis]
  have he (k : Fin n) : u k * (RCLike.re (LinearSL2.axis K i j k k) : ℂ) =
      (if k = i then u k else 0) - (if k = j then u k else 0) := by
    by_cases hki : k = i
    · subst k; simp [LinearSL2.axis,LinearSL2.order,hij,RCLike.algebraMap_eq_ofReal]
    by_cases hkj : k = j <;> simp [LinearSL2.axis,LinearSL2.order,hki,hkj,hij.symm,RCLike.algebraMap_eq_ofReal]
  simp only [he,Finset.sum_sub_distrib]
  simp

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
