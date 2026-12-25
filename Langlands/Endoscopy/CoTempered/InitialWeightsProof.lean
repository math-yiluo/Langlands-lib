import Langlands.Endoscopy.CoTempered.InitialWeights
import Langlands.Endoscopy.Parameter.WeilSpectrumProof
import Langlands.Endoscopy.Parameter.BlockGammaProof
import Langlands.Endoscopy.Parameter.NormalizedGamma

/-! # Frobenius norms distinguish the weights of bounded Weil blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical Matrix
universe u

namespace InitialWeights
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n m' n' : ℕ+} (X : WeilArthurBlock F E m n) (Y : WeilArthurBlock F E m' n')

private theorem unit_norm (hX : ∀ z, X.φ.val (1,z) = 1) (w : weilSubgroup F E)
    {v : Fin m → ℂ} (hv : v ≠ 0) {z : ℂ}
    (he : (wdWeil (artinNorm F E) X.φ w).val *ᵥ v = z • v) : ‖z‖ = 1 := by
  let r : weilSubgroup F E →* ComplexGL (m.val * n.val) :=
    { toFun := fun a => X.A.val ((a,1),1)
      map_one' := map_one X.A.val
      map_mul' := fun a b => by
        rw [← map_mul]
        simp }
  obtain ⟨h, hh⟩ := WeilSpectrumProof.exists_core_of_isCompact.{0} r X.A.property.2
  apply WeilSpectrumProof.norm_eq_one_of_hasEigenvalue h _ (hh w)
  let j : Fin n := 0
  refine Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨ULift.up (GlobalGL.arthurColumn j v), Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩)
  · have hw : wdWeil (artinNorm F E) X.φ w = X.φ.val (w,1) := by
      let a := (artinNorm F E).diagonal w
      change X.φ.val (w,a) = _
      rw [show (w,a) = (w,1) * (1,a) by simp, map_mul, hX, mul_one]
    rw [hw] at he
    change ULift.up ((X.A.val ((w,1),1)).val *ᵥ GlobalGL.arthurColumn j v) =
      ULift.up (z • GlobalGL.arthurColumn j v)
    rw [X.tensor.act_first, he, map_smul]
  · intro h0
    apply hv
    apply GlobalGL.column_injective j
    rw [map_zero]
    exact congrArg ULift.down h0

private theorem twist_norm (hX : ∀ z, X.φ.val (1,z) = 1) (hY : ∀ z, Y.φ.val (1,z) = 1)
    (χ ξ : weilSubgroup F E →ₜ* ℂˣ)
    (he : twistBasisEquiv χ X.base = twistBasisEquiv ξ Y.base) (w : weilSubgroup F E) :
    ‖(χ w : ℂ)‖ = ‖(ξ w : ℂ)‖ := by
  have he' := congrArg (underlyingClass _) he
  rw [underlyingClass_twistBasisEquiv, underlyingClass_twistBasisEquiv] at he'
  obtain ⟨e⟩ : Nonempty (FiniteRepresentation.Equiv
      (FiniteRepresentation.twist χ.toMonoidHom X.weil.val)
      (FiniteRepresentation.twist ξ.toMonoidHom Y.weil.val)) := Quotient.exact he'
  let f : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m' → ℂ) := e.toLinearEquiv
  let A := (wdWeil (artinNorm F E) X.φ w).val
  let B := (wdWeil (artinNorm F E) Y.φ w).val
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hAv : A *ᵥ v = z • v := hv.apply_eq_smul
  have hz' := unit_norm X hX w hv.2 hAv
  have h : f ((χ w : ℂ) • (A *ᵥ v)) = (ξ w : ℂ) • (B *ᵥ f v) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap w v
  rw [hAv, map_smul, map_smul, smul_smul] at h
  have hB : B *ᵥ f v = ((χ w : ℂ) * z / (ξ w : ℂ)) • f v := by
    rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ (ξ w).ne_zero]
  have hf : f v ≠ 0 := fun heq => hv.2 (f.injective (heq.trans (map_zero f).symm))
  have hz'' := unit_norm Y hY w hf hB
  rw [norm_div, norm_mul, hz', mul_one, div_eq_iff (norm_ne_zero_iff.mpr (ξ w).ne_zero),
    one_mul] at hz''
  exact hz''

private theorem power (F : PadicField.{u} p) (E : Extension F) (i : ℤ) :
    ‖(((artinNorm F E).halfCharacter ^ i) (parameterFrobenius F E).val : ℂ)‖ =
      Real.sqrt (residueCardinality F E) ^ i := by
  let w := (parameterFrobenius F E).val
  let ev : (weilSubgroup F E →ₜ* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ w, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change ‖(ev ((artinNorm F E).halfCharacter ^ i) : ℂ)‖ = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow]
  change ‖((artinNorm F E).half (parameterFrobenius F E).val : ℂ)‖ ^ i = _
  rw [BlockGamma.half_on_frobenius, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem compare (hX : ∀ z, X.φ.val (1,z) = 1) (hY : ∀ z, Y.φ.val (1,z) = 1)
    {i k : ℤ} (he : twistBasisEquiv ((artinNorm F E).halfCharacter ^ i) X.base =
      twistBasisEquiv ((artinNorm F E).halfCharacter ^ k) Y.base) :
    X.base = Y.base ∧ i = k := by
  have h := twist_norm X Y hX hY _ _ he (parameterFrobenius F E).val
  rw [power, power] at h
  have hq : 1 < residueCardinality F E := by
    change (1 : ℝ) < ((fieldData F E).residueCardinality : ℝ)
    exact_mod_cast (fieldData F E).residueCardinality_gt_one
  have hs : 1 < Real.sqrt (residueCardinality F E) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hq
  have hik := (zpow_right_strictMono₀ hs).injective h
  subst k
  exact ⟨(twistBasisEquiv _).injective he, rfl⟩

end InitialWeights

theorem initialWeights : InitialWeightsStatement.{u} := by
  intro p hp F E m n m' n' X Y hX hY ρ hx hy
  rw [X.weights] at hx
  rw [Y.weights] at hy
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hx
  obtain ⟨k, _, hk⟩ := Multiset.mem_sum.mp hy
  have he := (Multiset.mem_singleton.mp hj).symm.trans (Multiset.mem_singleton.mp hk)
  unfold WeilNorm.arthurWeight at he
  obtain ⟨hb, hi⟩ := InitialWeights.compare X Y hX hY he
  exact ⟨hb, by omega⟩

end Langlands.Endoscopy.CoTempered
