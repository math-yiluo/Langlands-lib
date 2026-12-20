import Langlands.Endoscopy.Generic.RadicalModulus
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm

noncomputable section
open scoped NNReal ENNReal Topology
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure Filter MulAction HarmonicAnalysis QuotientIntegration
universe g

section
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private theorem det_sq_one (β : LinearMap.BilinForm F V) (hβ : β.Nondegenerate)
    (T : V →ₗ[F] V) (h : ∀ y z, β (T y) (T z) = β y z) : T.det * T.det = 1 := by
  let i := β.toDual hβ
  have he : T.dualMap.comp (i.conj T) = LinearMap.id := by
    ext φ v
    change β (T (i.symm φ)) (T v) = φ v
    rw [h]
    exact congrArg (fun p : Module.Dual F V => p v) (i.apply_symm_apply φ)
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj] at hd
  exact hd

private theorem quotient_det (B : LinearMap.BilinForm F V) (hB : B.IsAlt)
    (T : V →ₗ[F] V) (t : F) (h : ∀ y z, t ^ 2 * B (T y) (T z) = B y z)
    (hp : B.ker ≤ B.ker.comap T) :
    (t ^ Module.finrank F (V ⧸ B.ker) * (B.ker.mapQ B.ker T hp).det) ^ 2 = 1 := by
  let S := B.ker
  have hS : S ≤ B.flip.ker := by
    intro y hy
    rw [LinearMap.mem_ker]
    ext z
    apply hB.isRefl
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) z
  let β : LinearMap.BilinForm F (V ⧸ S) := LinearMap.liftQ₂ S S B le_rfl hS
  have hn : β.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro y hy
    obtain ⟨v, rfl⟩ := S.mkQ_surjective y
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    rw [show S = B.ker from rfl, LinearMap.mem_ker]
    ext z
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) (S.mkQ z)
  let D := S.mapQ S T hp
  have hd : ∀ y z, β ((t • D) y) ((t • D) z) = β y z := by
    intro y z
    obtain ⟨v, rfl⟩ := S.mkQ_surjective y
    obtain ⟨w, rfl⟩ := S.mkQ_surjective z
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    change t * (t * B (T v) (T w)) = B v w
    rw [← mul_assoc, ← sq, h]
  have hh := det_sq_one β hn (t • D) hd
  rw [← sq, LinearMap.det_smul] at hh
  exact hh

private theorem radical_char [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (B : LinearMap.BilinForm F V) (hB : B.IsAlt) (T : V ≃ₗ[F] V) (t : Fˣ)
    (h : ∀ y z, (t : F) ^ 2 * B (T y) (T z) = B y z) :
    ∃ R : B.ker ≃ₗ[F] B.ker, (∀ y, (R y : V) = T y) ∧
      distribHaarChar F (LinearEquiv.det R) / distribHaarChar F (LinearEquiv.det T) =
        distribHaarChar F t ^ Module.finrank F (V ⧸ B.ker) := by
  have hk : ∀ y, T y ∈ B.ker ↔ y ∈ B.ker := by
    intro y
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro hy z
      rw [← h, hy, mul_zero]
    · intro hy z
      obtain ⟨w, rfl⟩ := T.surjective z
      exact (mul_eq_zero.mp ((h y w).trans (hy w))).resolve_left (pow_ne_zero _ t.ne_zero)
  have hp : B.ker ≤ B.ker.comap T.toLinearMap := fun y hy => (hk y).2 hy
  have hm : B.ker.map T.toLinearMap = B.ker := by
    ext z
    obtain ⟨y, rfl⟩ := T.surjective z
    rw [Submodule.mem_map_equiv, T.symm_apply_apply, hk]
  let R := T.ofSubmodules B.ker B.ker hm
  refine ⟨R, fun _ => rfl, ?_⟩
  let d := Module.finrank F (V ⧸ B.ker)
  have hd := LinearMap.det_eq_det_mul_det B.ker T.toLinearMap hp
  change T.toLinearMap.det = R.toLinearMap.det * _ at hd
  have hq := quotient_det B hB T.toLinearMap t h hp
  have hu : (LinearEquiv.det T * t ^ d) ^ 2 = (LinearEquiv.det R) ^ 2 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, LinearEquiv.coe_det, hd]
    rw [mul_assoc, mul_comm _ ((t : F) ^ d), mul_pow, hq, mul_one]
  let χ : Fˣ →* ℝ≥0 := distribHaarChar F
  have hh : χ (LinearEquiv.det T) * χ t ^ d = χ (LinearEquiv.det R) := by
    have hm' := congrArg χ hu
    simp only [map_pow, map_mul, sq] at hm'
    apply NNReal.eq
    apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
    exact_mod_cast hm'
  exact (div_eq_iff ((Group.isUnit (LinearEquiv.det T)).map χ).ne_zero).2 (by rw [mul_comm]; exact hh.symm)
end

private theorem LocalHaarChart.modulus {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [mG : MeasurableSpace G] [BorelSpace G] {e : V → G} (he : LocalHaarChart e)
    (T : V ≃ₗ[F] V) (α : G ≃ₜ* G) (h : ∀ᶠ y in 𝓝 0, e (T y) = α (e y)) :
    mulEquivHaarChar α = distribHaarChar F (LinearEquiv.det T) := by
  have hb : mG = borel G := BorelSpace.measurable_eq
  subst mG
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  let := borel G
  have := locallyCompactSpace_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  obtain ⟨μ, hm, ν, hn, U, hU, he⟩ := he
  have hc : Continuous T := continuous_of_linearMap' T.toLinearMap
  have hT : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hc.tendsto 0
  obtain ⟨W, hW, hWo, hz⟩ := mem_nhds_iff.mp (inter_mem hU (inter_mem (hT hU) h))
  obtain ⟨K, hK, h₀, hKW⟩ := exists_compact_subset hWo hz
  have hsub := hKW.trans hW
  have hK' := he K (fun y hy => (hsub hy).1) hK
  have hTK := he (T '' K) (Set.image_subset_iff.mpr (fun y hy => (hsub hy).2.1)) (hK.image hc)
  have hi : α '' (e '' K) = e '' (T '' K) := by
    rw [Set.image_image, Set.image_image]
    exact Set.EqOn.image_eq (fun y hy => ((hsub hy).2.2).symm)
  have ha := congrArg (fun m : Measure G => m (e '' K)) (mulEquivHaarChar_smul_eq_comap ν α)
  change (mulEquivHaarChar α • ν) (e '' K) = (ν.comap α) (e '' K) at ha
  have hem : MeasurableEmbedding α := α.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [hem.comap_apply, Measure.smul_apply,
    hi, hK'.2, hTK.2] at ha
  have hd := congrArg (fun m : Measure V => m K) (map_linearEquiv_addHaar μ T.symm)
  have hs : Continuous T.symm := continuous_of_linearMap' T.symm.toLinearMap
  change μ.map T.symm K = (_ • μ) K at hd
  rw [Measure.map_apply hs.measurable hK.measurableSet, LinearEquiv.det_symm, map_inv,
    show (distribHaarChar F (LinearEquiv.det T)⁻¹)⁻¹ = distribHaarChar F (LinearEquiv.det T) by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, inv_mul_cancel, map_one], Measure.smul_apply] at hd
  rw [show T.symm ⁻¹' K = T '' K from (T.toEquiv.image_eq_preimage_symm K).symm] at hd
  have hp := measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp h₀)
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj hp.ne' hK.measure_lt_top.ne).mp (ha.trans hd))

/-- The relative modulus is the inverse of the absolute determinant on
the quotient by the radical. -/
theorem radicalModulus : RadicalModulusStatement := by
  intro F _ _ _ _ G _ _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ ω x e e' hω hi he he' heq hu t
  let S := stabilizer G x
  obtain ⟨u, hx, hchart⟩ := hu t
  let T := DistribMulAction.toLinearEquiv F Y u
  let α : G ≃ₜ* G :=
    { toMulEquiv := MulAut.conj u
      continuous_toFun := by change Continuous (fun g => u * g * u⁻¹); fun_prop
      continuous_invFun := by change Continuous (fun g => u⁻¹ * g * u); fun_prop }
  have hnorm : ∀ g, α g ∈ S ↔ g ∈ S := by
    intro g
    change (u * g * u⁻¹) • x = x ↔ g • x = x
    have hc : ∀ k : G, k • (t ^ 2 • x) = t ^ 2 • (k • x) := by
      intro k
      simp only [Units.smul_def, smul_comm k]
    have hh : (u * g * u⁻¹) • (t ^ 2 • x) = u • (g • x) := by
      rw [← hx, mul_smul, inv_smul_smul, mul_smul]
    rw [← (MulAction.injective (t ^ 2)).eq_iff, ← hc, hh, ← hx,
      (MulAction.injective u).eq_iff]
  refine ⟨u, α, hx, fun _ => rfl, hnorm, ?_⟩
  intro _ _ _
  have hs : ∀ y z, (t : F) ^ 2 * ω x (T y) (T z) = ω x y z := by
    intro y z
    have hz := hi u x y z
    rw [hx, Units.smul_def, Units.val_pow_eq_pow_val, map_smul ω] at hz
    exact hz
  obtain ⟨R, hR, hc⟩ := radical_char (ω x) hω T t hs
  have hcr : Continuous R := continuous_of_linearMap' R.toLinearMap
  have hr : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hcr.tendsto 0
  have hs' : Tendsto (ω x).ker.subtype (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto _
  have hchart' : ∀ᶠ y in 𝓝 0, e' (R y) = subgroupAutomorphism S α hnorm (e' y) := by
    filter_upwards [heq, hr.eventually heq, hs'.eventually hchart] with y hy hy' hv
    apply Subtype.ext
    change (e' (R y) : G) = u * (e' y : G) * u⁻¹
    rw [hy', hy, hR]
    exact hv
  have : SecondCountableTopology (stabilizer G x) :=
    TopologicalSpace.Subtype.secondCountableTopology (S : Set G)
  rw [he.modulus T α hchart, he'.modulus R _ hchart']
  exact hc

end Langlands.Endoscopy.Generic
