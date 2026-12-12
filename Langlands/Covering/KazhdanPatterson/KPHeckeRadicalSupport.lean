import Langlands.Covering.KazhdanPatterson.KPSplitUnitHeckeIntegrals
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.Representation.Plancherel.LocalFieldUnits

/-! # Compact support on the radical in the spherical constant term -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa MeasureTheory
open NormalizedTwoCocycle.Extension (projection projection_surjective projection_sectionMap sectionMap)
open Plancherel (fieldNormUnits fieldNormUnits_val fieldNormUnits_ker)
open _root_.Topology (IsClosedEmbedding)
open scoped Pointwise

attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "K" => TwistedVanDijk.integralGL F r

/-- The radical coordinates in the central double coset of `x`, on the translate by `d`. -/
def kpRadicalDoubleCosetSlice (B : BlockShape r) (d x : G) : Set (B.unipotentSubgroup F) :=
  {u | ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ z : Fˣ, d * u.val = k₁ * x * scalar z * k₂}

private theorem fieldNormUnits_determinant_eq_one {k : G} (hk : k ∈ K) :
    fieldNormUnits F (determinant k) = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [fieldNormUnits_val]
  exact abs_det_integralGL (mem_integralRange_of_mem_integralGL hk)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_mem_integralGL_of_pow_mem {w : Fˣ} (hw : w ^ r ∈ FML.unitGroup F) :
    scalar w ∈ K := by
  rw [← diagonalUnits_const_eq_scalar, diagonalUnits_mem_integralSubgroup_iff]
  intro i
  exact mem_unitGroup_of_pow_mem (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hw

/-- A radical slice of a central spherical double coset is compact. -/
theorem isCompact_kpRadicalDoubleCosetSlice (B : BlockShape r) (d x : G) :
    IsCompact (kpRadicalDoubleCosetSlice B d x) := by
  classical
  let S := kpRadicalDoubleCosetSlice B d x
  rcases S.eq_empty_or_nonempty with hS | ⟨u₀, hu₀⟩
  · rw [show kpRadicalDoubleCosetSlice B d x = ∅ from hS]
    exact isCompact_empty
  let ω := (fieldNormUnits F).comp (determinant (n := r) (R := F))
  have hscalar {u : B.unipotentSubgroup F} {k₁ k₂ : G} {z : Fˣ}
      (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (h : d * u.val = k₁ * x * scalar z * k₂) :
      ω x * fieldNormUnits F (z ^ r) = ω d := by
    have hω : ω u.val = 1 := by
      change fieldNormUnits F (determinant u.val) = 1
      rw [B.determinant_eq_one_of_mem_unipotentSubgroup u.property, map_one]
    have hωk₁ : ω k₁ = 1 := fieldNormUnits_determinant_eq_one hk₁
    have hωk₂ : ω k₂ = 1 := fieldNormUnits_determinant_eq_one hk₂
    have hz : ω (scalar z) = fieldNormUnits F (z ^ r) := by
      change fieldNormUnits F (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.scalar (Fin r) z)) = _
      rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    have hωeq := congrArg ω h
    simp only [map_mul, hω, hωk₁, hωk₂, hz, mul_one, one_mul] at hωeq
    exact hωeq.symm
  obtain ⟨k₁₀, hk₁₀, k₂₀, hk₂₀, z₀, h₀⟩ := hu₀
  let c : G × G → G := fun k => k.1 * x * scalar z₀ * k.2
  let C := c '' ((K : Set G) ×ˢ (K : Set G))
  have hK := TwistedVanDijk.isCompact_integralGL (E := F) r
  have hC : IsCompact C := (hK.prod hK).image
    (((continuous_fst.mul continuous_const).mul continuous_const).mul continuous_snd)
  let e : B.unipotentSubgroup F → G := fun u => d * u.val
  have he : IsClosedEmbedding e := (Homeomorph.mulLeft d).isClosedEmbedding.comp
    (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal
  have hS : S = e ⁻¹' C := by
    ext u
    constructor
    · rintro ⟨k₁, hk₁, k₂, hk₂, z, h⟩
      have hpow : fieldNormUnits F (z ^ r) = fieldNormUnits F (z₀ ^ r) :=
        mul_left_cancel ((hscalar hk₁ hk₂ h).trans (hscalar hk₁₀ hk₂₀ h₀).symm)
      have hquot : (z / z₀) ^ r ∈ FML.unitGroup F := by
        rw [← fieldNormUnits_ker F, MonoidHom.mem_ker, div_pow, map_div, hpow, div_self']
      have hmem : scalar (z / z₀) ∈ K := scalar_mem_integralGL_of_pow_mem hquot
      have hz : scalar (n := r) z = scalar z₀ * scalar (z / z₀) := by
        rw [← map_mul, mul_comm z₀, div_mul_cancel]
      refine ⟨(k₁, scalar (z / z₀) * k₂), ⟨hk₁, Subgroup.mul_mem _ hmem hk₂⟩, ?_⟩
      change k₁ * x * scalar z₀ * (scalar (z / z₀) * k₂) = d * u.val
      simpa only [hz, mul_assoc] using h.symm
    · rintro ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, h⟩
      exact ⟨k₁, hk₁, k₂, hk₂, z₀, h.symm⟩
  rw [show kpRadicalDoubleCosetSlice B d x = e ⁻¹' C from hS]
  exact he.isCompact_preimage hC

/-- A spherical coset function has compact support along every translate of the radical. -/
theorem IsSphericalCosetFunction.hasCompactSupport_radical
    {x : G} {b : ℂ} {χ : Fˣ →* ℂˣ} {f : G → ℂ}
    (hf : IsSphericalCosetFunction K scalar χ x b f) (B : BlockShape r) (d : G) :
    HasCompactSupport (fun u : B.unipotentSubgroup F => f (d * u.val)) := by
  refine (isCompact_kpRadicalDoubleCosetSlice B d x).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ (isCompact_kpRadicalDoubleCosetSlice B d x).isClosed
  intro u hu
  exact Classical.not_not.mp (mt (hf.2 (d * u.val)) hu)

/-- Projection into the ordinary group bounds the radical support of a covered coset function. -/
theorem IsSphericalCosetFunction.hasCompactSupport_coveredRadical
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
    (D : LocalSplitData (@projection (GeneralLinear r F) (rootsOfUnity n F) _ _ _ σ))
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {x : σ.Extension} {b : ℂ} {χ : Subgroup.center σ.Extension →* ℂˣ} {f : σ.Extension → ℂ}
    (hf : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χ x b f)
    (B : BlockShape r) (δ : σ.Extension) :
    HasCompactSupport (fun u : B.unipotentSubgroup F => f (δ * kpBlockRadicalLift σ hn B u)) := by
  have hC := isCompact_kpRadicalDoubleCosetSlice B (projection σ δ) (projection σ x)
  refine hC.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hC.isClosed)
  intro u hu
  obtain ⟨k₁, hk₁, k₂, hk₂, z, hz⟩ :=
    Classical.not_not.mp (mt (hf.2 (δ * kpBlockRadicalLift σ hn B u)) hu)
  obtain ⟨b₁, rfl⟩ := hk₁
  obtain ⟨b₂, rfl⟩ := hk₂
  have hK (k : D.base) : k.val ∈ K := by
    change k.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
    rw [← hD.1]
    exact k.property
  have hz' : projection σ z.val ∈ Subgroup.center G :=
    Subgroup.map_center_le_center (projection_surjective σ) ⟨z.val, z.property, rfl⟩
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz'
  obtain ⟨w, hw⟩ := hz'
  refine ⟨b₁.val, hK b₁, b₂.val, hK b₂, w, ?_⟩
  simpa only [map_mul, D.projects, projection_kpBlockRadicalLift, Subgroup.subtype_apply,
    ← hw] using congrArg (projection σ) hz

section Integral

variable (B : BlockShape r) [MeasurableSpace (B.unipotentSubgroup F)]
  [BorelSpace (B.unipotentSubgroup F)]
  (μ : Measure (B.unipotentSubgroup F)) [IsFiniteMeasureOnCompacts μ]

/-- Every spherical coset function is integrable on a translate of the radical. -/
theorem IsSphericalCosetFunction.integrable_radical
    {x : G} {b : ℂ} {χ : Fˣ →* ℂˣ} {f : G → ℂ}
    (hf : IsSphericalCosetFunction K scalar χ x b f) (d : G) :
    Integrable (fun u : B.unipotentSubgroup F => f (d * u.val)) μ :=
  ((hf.continuous (TwistedVanDijk.isOpen_integralGL r)).comp
    (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
    (hf.hasCompactSupport_radical B d)

/-- Every covered spherical coset function is integrable on a translate of the lifted radical. -/
theorem IsSphericalCosetFunction.integrable_coveredRadical
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
    (D : LocalSplitData (@projection (GeneralLinear r F) (rootsOfUnity n F) _ _ _ σ))
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {x : σ.Extension} {b : ℂ} {χ : Subgroup.center σ.Extension →* ℂˣ} {f : σ.Extension → ℂ}
    (hf : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χ x b f)
    (δ : σ.Extension) :
    Integrable (fun u : B.unipotentSubgroup F => f (δ * kpBlockRadicalLift σ hn B u)) μ := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  exact ((hf.continuous hD.compact_open.2).comp (continuous_const.mul
    (continuous_kpBlockRadicalLift σ hn B D))).integrable_of_hasCompactSupport
    (hf.hasCompactSupport_coveredRadical σ hn D hD B δ)

end Integral

end Langlands.KazhdanPatterson
