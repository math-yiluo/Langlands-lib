import Langlands.Endoscopy.LieKernel.CartanSaturationNilpotent
import Langlands.Endoscopy.LieKernel.WeylLinear
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # Parameter scaling for the volume of saturations -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open Weighted MeasureTheory MeasureTheory.Measure LieAlgebra Module Set
open scoped NNReal ENNReal _root_.Topology

universe u v
variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]

/-- A square dilation of the parameter set. -/
def scaled {T : Submodule F L} (a : F) (B : Set T) : Set T :=
  (fun y : T => a ^ 2 • y) '' B

lemma sat_map_iff {S : Set L} {g : L ≃ₗ⁅F⁆ L}
    (hg : ∀ c ∈ LieAlgebra.center F L, g c = c) (x : L) :
    g x ∈ sat F S ↔ x ∈ sat F S := by
  constructor
  · rintro ⟨y, hy, e, he, h⟩
    refine ⟨y, hy, e.trans g.symm, ?_, ?_⟩
    · intro c hc
      change g.symm (e c) = c
      rw [he c hc]
      exact (congrArg g.symm (hg c hc).symm).trans (g.symm_apply_apply c)
    · change g.symm (e y) = x
      rw [h, LieEquiv.symm_apply_apply]
  · rintro ⟨y, hy, e, he, rfl⟩
    refine ⟨y, hy, e.trans g, ?_, rfl⟩
    intro c hc
    change g (e c) = c
    rw [he c hc, hg c hc]

lemma sat_scaled_iff {T : Submodule F L} (B : Set T) (a : F) (x : L) :
    x ∈ sat F (T.subtype '' scaled a B) ↔ ∃ v ∈ sat F (T.subtype '' B), a ^ 2 • v = x := by
  constructor
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, e, he, rfl⟩
    refine ⟨e y.val, ⟨y.val, ⟨y, hy, rfl⟩, e, he, rfl⟩, ?_⟩
    change a ^ 2 • e y.val = e (a ^ 2 • y.val)
    rw [map_smul]
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, e, he, rfl⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 • y, ⟨y, hy, rfl⟩, rfl⟩, e, he, ?_⟩
    change e (a ^ 2 • y.val) = a ^ 2 • e y.val
    rw [map_smul]

lemma sat_pullback {T : Submodule F L} (B : Set T) {a : F} (ha : a ≠ 0)
    {g : L ≃ₗ⁅F⁆ L} (hg : ∀ c ∈ LieAlgebra.center F L, g c = c) (x : L) :
    a ^ 2 • g x ∈ sat F (T.subtype '' B) ↔ x ∈ sat F (T.subtype '' scaled a⁻¹ B) := by
  rw [← map_smul, sat_map_iff hg, sat_scaled_iff]
  constructor
  · intro hx
    exact ⟨_, hx, by rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha), one_smul]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 ha), one_smul]
    exact hv

variable [FiniteDimensional F L]

lemma discriminant_smul {x : L} (hx : lieDiscriminant F x ≠ 0) {c : F} (hc : c ≠ 0) :
    lieDiscriminant F (c • x) = c ^ finrank F (ad F L x).range * lieDiscriminant F x := by
  have hker : (ad F L (c • x)).ker = (ad F L x).ker := by rw [map_smul, LinearMap.ker_smul _ _ hc]
  have hsplit := WeylLinear.isCompl_ker_range hx
  have hcomm : ⁅c • x, x⁆ = 0 := by rw [smul_lie, lie_self, smul_zero]
  let D := (ad F L x).restrict (fun _ hy => WeylLinear.lie_mem_range (K := F) (lie_self x) hy)
  have h0 : lieDiscriminant F x = LinearMap.det D :=
    WeylLinear.lieDiscriminant_eq_det (lie_self x) hsplit rfl
  rw [WeylLinear.lieDiscriminant_eq_det hcomm hsplit hker, h0, ← LinearMap.det_smul]
  congr 1
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change ⁅c • x, (y : L)⁆ = c • ⁅x, (y : L)⁆
  rw [smul_lie]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

lemma volume_equiv {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (e : V ≃ₗ[F] V) (S : Set V) :
    μ (e '' S) = ENNReal.ofReal (absF (LinearMap.det e.toLinearMap)) * μ S := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  let f : V ≃ᵐ V :=
    { e.symm.toEquiv with
      measurable_toFun := (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).measurable
      measurable_invFun := (IsModuleTopology.continuous_of_linearMap e.toLinearMap).measurable }
  have heq : e '' S = f ⁻¹' S := by
    ext x
    change (∃ y ∈ S, e y = x) ↔ e.symm x ∈ S
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [LinearEquiv.symm_apply_apply],
      fun hx => ⟨_, hx, LinearEquiv.apply_symm_apply _ _⟩⟩
  rw [heq, ← f.map_apply S]
  change (μ.map e.symm) S = _
  rw [HarmonicAnalysis.map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv, map_inv, inv_inv,
    Measure.smul_apply, ENNReal.smul_def, ← LinearEquiv.coe_det,
    ← HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, ENNReal.ofReal_coe_nnreal,
    smul_eq_mul]

variable [TopologicalSpace L] [IsModuleTopology F L]

lemma volume_scaled [MeasurableSpace L] [BorelSpace L]
    {T : Submodule F L} (ν : Measure T) [ν.IsAddHaarMeasure]
    {a : F} (ha : a ≠ 0) (B : Set T) :
    ν (scaled a B) = ENNReal.ofReal (absF a) ^ (2 * finrank F T) * ν B := by
  let e : T ≃ₗ[F] T := LinearEquiv.smulOfUnit (Units.mk0 (a ^ 2) (pow_ne_zero _ ha))
  have he : e.toLinearMap = a ^ 2 • (1 : End F T) := rfl
  change ν (e '' B) = _
  rw [volume_equiv, he, LinearMap.det_smul, map_one, mul_one, ← pow_mul,
    map_pow, ENNReal.ofReal_pow ((absF).nonneg _)]

lemma Regular.scaled {T : Submodule F L} {B : Set T} {δ : ℝ}
    (hB : Regular T B δ) {a : F} (ha : a ≠ 0) :
    Regular T (CartanSaturation.scaled a B) (absF a ^ (finrank F L - finrank F T) * δ) := by
  refine ⟨isOpenMap_smul₀ (pow_ne_zero 2 ha) B hB.1,
    mul_pos (pow_pos ((absF).pos ha) _) hB.2.1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hk, hd⟩ := hB.2.2 y hy
  change (ad F L (a ^ 2 • y.val)).ker = T ∧ lieDiscriminantFactor F (a ^ 2 • y.val) = _
  have hne : lieDiscriminant F y.val ≠ 0 := by
    intro hz
    have hpos := hB.2.1
    rw [← hd, lieDiscriminantFactor, hz, map_zero, Real.sqrt_zero] at hpos
    exact lt_irrefl _ hpos
  have hr : finrank F (ad F L y.val).range = finrank F L - finrank F T := by
    have h := (ad F L y.val).finrank_range_add_finrank_ker
    rw [hk] at h
    omega
  refine ⟨by rw [map_smul, LinearMap.ker_smul _ _ (pow_ne_zero 2 ha), hk], ?_⟩
  rw [← hd, lieDiscriminantFactor, lieDiscriminantFactor, discriminant_smul hne (pow_ne_zero 2 ha),
    hr, map_mul, map_pow, map_pow, ← pow_mul, mul_comm 2, pow_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ((absF).nonneg a) _)]

end Langlands.Endoscopy.LieKernel.CartanSaturation
