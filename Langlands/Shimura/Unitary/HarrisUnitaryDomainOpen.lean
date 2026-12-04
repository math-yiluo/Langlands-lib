import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponents
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Mathlib.Topology.Algebra.Algebra

/-! # The norm-one domain inside the Harris similitude domain -/

noncomputable section

open Topology

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

local notation "σ" => harrisArchimedeanInvolution n I d
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "ν" => AlgebraInvolution.multiplier σ
local notation "j" => AlgebraInvolution.unitaryInclusion σ
local notation "X" => Gℝ ⧸ K∞
local notation "X₁" => HarrisUnitaryDomain n I d

/-- The norm-one domain embeds as a set in the similitude domain. -/
theorem harrisUnitaryDomainInclusion_injective :
    Function.Injective (harrisUnitaryDomainInclusion (n := n) (I := I) (d := d)) := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  change (QuotientGroup.mk (j a) : X) = QuotientGroup.mk (j b) at h
  apply QuotientGroup.eq.mpr
  change j (a⁻¹ * b) ∈ K∞
  simpa only [map_mul, map_inv] using QuotientGroup.eq.mp h

private abbrev PositiveGroup (n : ℕ) (I : Type) [DecidableEq I] (d : I) :=
  {a : HarrisRealGroup n I d //
    0 < (AlgebraInvolution.multiplier (harrisArchimedeanInvolution n I d) a : ℝˣ).val}

private theorem isOpen_positiveGroup : IsOpen {a : Gℝ | 0 < (ν a : ℝˣ).val} :=
  isOpen_lt continuous_const
    (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))

private theorem continuous_harrisAbsMultiplierRoot :
    Continuous (harrisAbsMultiplierRoot n I d) := by
  have h : Continuous (fun a : Gℝ => √|(ν a : ℝˣ).val|) :=
    Real.continuous_sqrt.comp
      ((Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)).abs)
  exact Units.continuous_iff.mpr ⟨h, h.inv₀ fun a =>
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Units.ne_zero (ν a)))⟩

private theorem continuous_harrisSplitCentralScalar :
    Continuous (harrisSplitCentralScalar n I d) := by
  apply Continuous.subtype_mk
  exact ((continuous_algebraMap ℝ M).units_map (algebraMap ℝ M).toMonoidHom).prodMk
    (continuous_id.pow 2)

private abbrev centralPart (a : Gℝ) : Gℝ :=
  harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d a)

private theorem multiplier_centralPart (a : PositiveGroup n I d) :
    ν (centralPart a.val) = ν a.val := by
  apply Units.ext
  change (√|(ν a.val : ℝˣ).val|) ^ 2 = (ν a.val : ℝˣ).val
  rw [abs_of_pos a.property, Real.sq_sqrt a.property.le]

private def normalized (a : PositiveGroup n I d) : G¹ :=
  (AlgebraInvolution.unitaryEquivKernel σ).symm ⟨a.val * (centralPart a.val)⁻¹, by
    change ν (a.val * (centralPart a.val)⁻¹) = 1
    rw [map_mul, map_inv, multiplier_centralPart a, mul_inv_cancel]⟩

private theorem continuous_normalized : Continuous (normalized (n := n) (I := I) (d := d)) := by
  have h : Continuous (fun a : Gℝ => a * (centralPart a)⁻¹) :=
    continuous_id.mul
      ((continuous_harrisSplitCentralScalar.comp continuous_harrisAbsMultiplierRoot).inv)
  exact (continuous_fst.comp (h.comp continuous_subtype_val).subtype_val).subtype_mk _

private theorem mk_normalized (a : PositiveGroup n I d) :
    harrisUnitaryDomainInclusion (QuotientGroup.mk (normalized a) : X₁) =
      (QuotientGroup.mk a.val : X) := by
  have h : j (normalized a) = a.val * (centralPart a.val)⁻¹ :=
    congrArg Subtype.val ((AlgebraInvolution.unitaryEquivKernel σ).apply_symm_apply _)
  change (QuotientGroup.mk (j (normalized a)) : X) = QuotientGroup.mk a.val
  apply QuotientGroup.eq.mpr
  rw [h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact harrisSplitCentralScalar_mem n I d _

private theorem multiplier_pos_of_mk_eq (hn : 0 < n) (a : G¹) (b : Gℝ)
    (h : (QuotientGroup.mk (j a) : X) = QuotientGroup.mk b) : 0 < (ν b : ℝˣ).val := by
  have hk := harrisKInfinity_multiplier_pos n I d hn ⟨_, QuotientGroup.eq.mp h⟩
  change 0 < (ν ((j a)⁻¹ * b) : ℝˣ).val at hk
  rw [map_mul, map_inv] at hk
  change 0 < (((1 : ℝˣ)⁻¹ * ν b : ℝˣ) : ℝ) at hk
  simpa only [inv_one, one_mul] using hk

/-- The image of each open in the norm-one domain is open in the similitude domain.
On the positive part of the group its pullback is given by scalar normalization. -/
theorem isOpenMap_harrisUnitaryDomainInclusion (hn : 0 < n) :
    IsOpenMap (harrisUnitaryDomainInclusion (n := n) (I := I) (d := d)) := by
  intro O hO
  let r : PositiveGroup n I d → X₁ := QuotientGroup.mk ∘ normalized
  have hr : Continuous r := QuotientGroup.continuous_mk.comp continuous_normalized
  rw [← (QuotientGroup.isQuotientMap_mk K∞).isCoinducing.isOpen_preimage]
  have he : (QuotientGroup.mk : Gℝ → X) ⁻¹' (harrisUnitaryDomainInclusion '' O) =
      (Subtype.val : PositiveGroup n I d → Gℝ) '' (r ⁻¹' O) := by
    ext b
    constructor
    · rintro ⟨y, hy, hb⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
      let a' : PositiveGroup n I d := ⟨b, multiplier_pos_of_mk_eq hn a b hb⟩
      refine ⟨a', ?_, rfl⟩
      change (QuotientGroup.mk (normalized a') : X₁) ∈ O
      rwa [harrisUnitaryDomainInclusion_injective ((mk_normalized a').trans hb.symm)]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨r a, ha, mk_normalized a⟩
  rw [he]
  exact (isOpen_positiveGroup (n := n) (I := I) (d := d)).isOpenMap_subtype_val _ (hO.preimage hr)

/-- The norm-one domain is an open subspace of the full domain. -/
theorem isOpenEmbedding_harrisUnitaryDomainInclusion (hn : 0 < n) :
    IsOpenEmbedding (harrisUnitaryDomainInclusion (n := n) (I := I) (d := d)) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_harrisUnitaryDomainInclusion
    harrisUnitaryDomainInclusion_injective (isOpenMap_harrisUnitaryDomainInclusion hn)

/-- An element taking one point in a fixed translated unitary domain to another has
positive real multiplier. -/
theorem harris_multiplier_pos_of_smul_slice (hn : 0 < n) (t a : Gℝ) (x y : X₁)
    (h : t • (harrisUnitaryDomainInclusion y : X) = a • (t • harrisUnitaryDomainInclusion x)) :
    0 < (ν a : ℝˣ).val := by
  have he : harrisUnitaryDomainInclusion y =
      (t⁻¹ * a * t) • (harrisUnitaryDomainInclusion x : X) := by
    have e := congrArg (fun z : X => t⁻¹ • z) h
    simpa only [mul_smul, inv_smul_smul] using e
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  change (QuotientGroup.mk (j u) : X) = QuotientGroup.mk (t⁻¹ * a * t * j v) at he
  have hk := QuotientGroup.eq.mp he
  have heν : ν ((j u)⁻¹ * (t⁻¹ * a * t * j v)) = ν a := by
    rw [map_mul, map_inv, map_mul, map_mul, map_mul, map_inv]
    change (1 : ℝˣ)⁻¹ * ((ν t)⁻¹ * ν a * ν t * 1) = ν a
    rw [inv_one, one_mul, mul_one, mul_comm (ν t)⁻¹ (ν a), mul_assoc, inv_mul_cancel, mul_one]
  rw [← heν]
  exact harrisKInfinity_multiplier_pos n I d hn ⟨_, hk⟩

end Langlands.Shimura
