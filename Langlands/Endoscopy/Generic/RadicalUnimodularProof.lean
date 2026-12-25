import Langlands.Endoscopy.Generic.RadicalUnimodular
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.Analysis.Local.ModularCompactAverage
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Determinants on alternating radicals and conjugation of compact sets -/

noncomputable section
open scoped Topology NNReal ENNReal
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure Filter HarmonicAnalysis
namespace RadicalUnimodular
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem det_sq_one (β : LinearMap.BilinForm F V) (hβ : β.Nondegenerate)
    (T : V →ₗ[F] V) (h : ∀ y z, β (T y) (T z) = β y z) : T.det ^ 2 = 1 := by
  let i := β.toDual hβ
  have he : T.dualMap.comp (i.conj T) = LinearMap.id := by
    ext φ v
    change β (T (i.symm φ)) (T v) = φ v
    rw [h]
    exact congrArg (fun p : Module.Dual F V => p v) (i.apply_symm_apply φ)
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj] at hd
  rwa [sq]

private theorem quotient_det (B : LinearMap.BilinForm F V) (hB : B.IsAlt)
    (T : V →ₗ[F] V) (h : ∀ y z, B (T y) (T z) = B y z)
    (hp : B.ker ≤ B.ker.comap T) :
    (B.ker.mapQ B.ker T hp).det ^ 2 = 1 := by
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
  apply det_sq_one β hn D
  intro y z
  obtain ⟨v,rfl⟩ := S.mkQ_surjective y
  obtain ⟨w,rfl⟩ := S.mkQ_surjective z
  exact h v w

theorem restrict (β B : LinearMap.BilinForm F V) (T : V ≃ₗ[F] V)
    (hβ : β.Nondegenerate) (hB : B.IsAlt) (ht : ∀ y z, β (T y) (T z) = β y z)
    (h : ∀ y z, B (T y) (T z) = B y z) :
    ∃ R : B.ker ≃ₗ[F] B.ker, (∀ y, (R y : V) = T y) ∧ (LinearEquiv.det R) ^ 2 = 1 := by
  have hk (y : V) : T y ∈ B.ker ↔ y ∈ B.ker := by
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro hy z
      rw [← h, hy]
    · intro hy z
      obtain ⟨w,rfl⟩ := T.surjective z
      rw [h,hy]
  have hp : B.ker ≤ B.ker.comap T.toLinearMap := fun y hy => (hk y).2 hy
  have hm : B.ker.map T.toLinearMap = B.ker := by
    ext z
    obtain ⟨y,rfl⟩ := T.surjective z
    rw [Submodule.mem_map_equiv, T.symm_apply_apply, hk]
  let R := T.ofSubmodules B.ker B.ker hm
  refine ⟨R,fun _ => rfl,?_⟩
  have hd := det_sq_one β hβ T.toLinearMap ht
  rw [LinearMap.det_eq_det_mul_det B.ker T.toLinearMap hp, mul_pow,
    quotient_det B hB T.toLinearMap h hp, mul_one] at hd
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, Units.val_one]
  exact hd

theorem chart [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace V] [IsModuleTopology F V]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (T : V ≃ₗ[F] V) (e : V → G) (u : G) (he : LocalHaarChart e)
    (hd : (LinearEquiv.det T) ^ 2 = 1) (h : ∀ᶠ y in 𝓝 0, e (T y) = u * e y * u⁻¹) :
    modularCharacter u = 1 := by
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := locallyCompactSpace_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  obtain ⟨μ, hm, ν, hn, U, hU, he⟩ := he
  have hc : Continuous T := continuous_of_linearMap' T.toLinearMap
  have hT : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hc.tendsto 0
  obtain ⟨W,hW,hWo,hz⟩ := mem_nhds_iff.mp (inter_mem hU (inter_mem (hT hU) h))
  obtain ⟨K,hK,h₀,hKW⟩ := exists_compact_subset hWo hz
  have hsub := hKW.trans hW
  have hK' := he K (fun y hy => (hsub hy).1) hK
  have hTK := he (T '' K) (Set.image_subset_iff.mpr (fun y hy => (hsub hy).2.1)) (hK.image hc)
  have hs : distribHaarChar F (LinearEquiv.det T) = 1 := by
    have hh := congrArg (distribHaarChar F) hd
    rw [map_pow, map_one, sq, ← one_mul (1 : ℝ≥0)] at hh
    apply NNReal.eq
    apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
    exact_mod_cast hh
  have ht := congrArg (fun m : Measure V => m (T '' K)) (map_linearEquiv_addHaar μ T)
  change μ.map T (T '' K) = (_ • μ) (T '' K) at ht
  rw [Measure.map_apply hc.measurable (hK.image hc).measurableSet,
    Set.preimage_image_eq _ T.injective, hs, inv_one, one_smul] at ht
  have hi : (fun p => u⁻¹ * p * u) ⁻¹' (e '' K) = e '' (T '' K) := by
    rw [Set.image_image]
    ext z
    constructor
    · rintro ⟨y,hy,heq⟩
      refine ⟨y,hy,?_⟩
      change e y = u⁻¹ * z * u at heq
      change e (T y) = z
      rw [(hsub hy).2.2,heq]
      group
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y,hy,?_⟩
      change e y = u⁻¹ * e (T y) * u
      rw [(hsub hy).2.2]
      group
  have ha := ModularCompactAverage.measure_preimage_conj ν u hK'.1.measurableSet
  rw [hi,hK'.2,hTK.2,← ht] at ha
  have hp := measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp h₀)
  apply ENNReal.coe_injective
  apply (ENNReal.mul_left_inj hp.ne' hK.measure_lt_top.ne).mp
  rw [ENNReal.coe_one,one_mul,← ha]

end RadicalUnimodular

theorem radicalUnimodular : RadicalUnimodularStatement := by
  intro F _ _ _ _ V _ _ _ _ _ G _ _ _ _ _ _ β B T e u hβ hB ht h he hc
  obtain ⟨R,hr,hd⟩ := RadicalUnimodular.restrict β B T hβ hB ht h
  apply RadicalUnimodular.chart R e u he hd
  filter_upwards [hc] with y hy
  exact hy _ (hr y)

end Langlands.Endoscopy.Generic
