import Langlands.Covering.KazhdanPatterson.KPFixedLevelSectionGrowth
import Langlands.Covering.KazhdanPatterson.KPConstantTermBorelBandMoments
import Langlands.Covering.KazhdanPatterson.KPCoverBorelData
import Langlands.Covering.GenuineBorelColumnLift
import Langlands.Covering.CentralCoverUniformGrowthCompare

/-! # Compact control of fixed-level Kazhdan–Patterson sections -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter NumberField
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped CategoryTheory.MonObj NNReal Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  (hl : IsKPEisensteinExponent D c ω l)

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

/-- The lifts of products of a diagonal tuple with coordinates in `C` and a
point of the standard compact subgroup. -/
def kpEisensteinCompactRepresentativeSet (C : Set (Ideles K)) : Set E :=
  p ⁻¹' ((fun q : Fin r → Ideles K => (diagonalGL q : AdelicGL K r)) ''
    Set.univ.pi (fun _ => C) * (standardCompact K r : Set (AdelicGL K r)))

include hl in
/-- Every point of the cover has a compact representative that computes the norm
of each inducing section after multiplication by the spherical weight. -/
theorem exists_kpEisensteinSections_compact_control :
    ∃ C : Set E, IsCompact C ∧ ∀ x : E, ∃ y ∈ C, ∀ f ∈ 𝒮,
      ‖f x‖ = iwasawaWeight K r (fun i => l i + borelRho r i) (p x) * ‖f y‖ := by
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hcent := kpNumberFieldAdelicProjection_ker_le_center D
  let hpow := kpNumberFieldAdelicProjection_ker_pow_eq_one D hA
  let j := borelUnipotentSplitting hcent hpow (NeZero.pos n) hsurj
  have hj : IsCompatibleBorelLift U j.val :=
    isCompatibleBorelLift_splitting U (NeZero.pos n) hcent hpow hsurj
  obtain ⟨C, hC, hremainder⟩ := exists_isCompact_idele_power_remainders K n
  have hC₀ : IsCompact (kpEisensteinCompactRepresentativeSet D C) :=
    isCompact_preimage_kpNumberFieldAdelicProjection D hOpen hπ
      (((isCompact_univ_pi fun _ => hC).image (continuous_diagonalGL K r)).mul
        (isCompact_standardCompact K r))
  refine ⟨kpEisensteinCompactRepresentativeSet D C, hC₀, ?_⟩
  intro x
  obtain ⟨b, k, hx, hb, hk⟩ := exists_isStandardIwasawaFactorization K r (p x)
  let b₀ : upperTriangularSubgroup r (Adeles K) := ⟨b, hb⟩
  let t (i : Fin r) : Ideles K := upperTriangularDiagonal K r b₀ i
  let dm := GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin r) (Adeles K)
  let u₀ := b * (dm t)⁻¹
  have hu₀ : u₀ ∈ upperUnipotent r (Adeles K) := by
    change IsUnitriangular ((b * (dm t)⁻¹).val)
    rw [← map_inv, Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact isUnitriangular_mul_diagonal hb t (fun _ => rfl)
  let u : upperUnipotent r (Adeles K) := ⟨u₀, hu₀⟩
  have hpu : p (j.val u) = u₀ := j.property u
  choose a s q hq hts hnorms using fun i => hremainder (t i)
  let dRat := GroupScheme.GeneralLinear.diagonalMatrixUnits K a
  have hprat : p (σ dRat) = dm (fun i => diagonalUnits K (a i)) := by
    rw [hσ]
    apply Units.ext
    ext i j
    simp only [AdelicGL.rational_apply, dRat, dm, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      Matrix.diagonal_apply]
    split_ifs
    · rfl
    · exact map_zero _
  obtain ⟨m, hm⟩ := hsurj (dm (s ^ n))
  change p m = dm (s ^ n) at hm
  let m₀ : kpPowerCenterPreimage D c := ⟨m, by
    change p m ∈ kpPowerCenterImage K r n c
    refine ⟨s ^ n, ?_, hm.symm⟩
    exact pi_mem_scalarPiSubgroup fun i => ⟨s i, rfl⟩⟩
  let z := j.val u * (σ dRat * m)
  let y := z⁻¹ * x
  have hdecomp : p z * (dm q * k) = p x := by
    have ht : t = ((fun i => diagonalUnits K (a i)) * s ^ n) * q := funext hts
    have hdm : dm t = (dm (fun i => diagonalUnits K (a i)) * dm (s ^ n)) * dm q := by
      rw [ht, map_mul, map_mul]
    dsimp only [z]
    rw [hx, map_mul, map_mul, hpu, hprat, hm]
    dsimp only [u₀]
    rw [hdm]
    group
  have hy : p y = dm q * k := by
    dsimp only [y]
    rw [map_mul, map_inv, ← hdecomp, inv_mul_cancel_left]
  have hyC : y ∈ kpEisensteinCompactRepresentativeSet D C := by
    change p y ∈ (fun q : Fin r → Ideles K => (diagonalGL q : AdelicGL K r)) ''
      Set.univ.pi (fun _ => C) * (standardCompact K r : Set (AdelicGL K r))
    rw [hy]
    refine Set.mul_mem_mul ⟨q, fun i _ => hq i, ?_⟩ hk
    exact Units.ext rfl
  have hmod : ‖(borelHalfModulus p ⟨m₀, kpPowerCenterPreimage_le_borelPreimage D c m₀.2⟩ : ℂ)‖ =
      ∏ i, ((IdeleAbsoluteValue.full K ((s ^ n) i) : ℝ≥0) : ℝ) ^ borelRho r i := by
    let mB : borelPreimage p := ⟨m₀, kpPowerCenterPreimage_le_borelPreimage D c m₀.2⟩
    have hcast : (p).subgroupComap _ mB =
        ⟨(borelDiagonal K r (s ^ n)).val, (BlockShape.singletons_mem_parabolic_iff _ _).mpr
          (borelDiagonal K r (s ^ n)).2⟩ := Subtype.ext hm
    change ‖(parabolicHalfCharacter K (BlockShape.singletons r) ((p).subgroupComap _ mB) : ℂ)‖ = _
    rw [hcast]
    exact norm_parabolicHalfCharacter_borelDiagonal K r (s ^ n)
  have hweight : ‖(ω m₀ : ℂ)‖ *
      ‖(borelHalfModulus p ⟨m₀, kpPowerCenterPreimage_le_borelPreimage D c m₀.2⟩ : ℂ)‖ =
      iwasawaWeight K r (fun i => l i + borelRho r i) (p x) := by
    rw [hl m₀ (s ^ n) hm, hmod, hx, iwasawaWeight_borel_mul_compact K r _ b₀ ⟨k, hk⟩]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change (((IdeleAbsoluteValue.full K (s i ^ n) : ℝ≥0) : ℝ) ^ l i) *
      (((IdeleAbsoluteValue.full K (s i ^ n) : ℝ≥0) : ℝ) ^ borelRho r i) = _
    rw [hnorms i, ← Real.rpow_add (NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K (t i)).ne_zero)) (l i) (borelRho r i)]
    rfl
  refine ⟨y, hyC, fun f hf => ?_⟩
  obtain ⟨hind, hrat⟩ := Submodule.mem_inf.mp hf
  obtain ⟨_, _, _, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω f).mp hind
  have hrat := (mem_rationalTorusInvariantFunctions σ f).mp hrat
  have hxy : x = j.val u * (σ dRat * (m * y)) := by
    simpa only [y, z, mul_assoc] using (mul_inv_cancel_left z x).symm
  calc
    ‖f x‖ = ‖f (m * y)‖ := by
      rw [hxy, invariant_borelLift_of_block U j.val hj f hunip, hrat a]
    _ = _ := by
      change ‖f ((m₀ : E) * y)‖ = _
      rw [htor, norm_mul, norm_mul, hweight]

section FixedLevel

open UniformGrowthFrechetSpace
open scoped ENNReal

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

local notation "std" => GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
local notation "π₀" => linearSchemeProjection p
local notation "k" => kpSectionGrowthExponent K l

include hl in
/-- Local uniform continuity in the parameter on compact sets, for every enveloping
derivative, gives continuity of a family in the fixed-level topology. -/
theorem kpFixedLevelSectionSpace.continuous_of_compactEnvelopingDerivatives
    (hr : 0 < r) (hstd : GroupScheme.IsClosedSubgroup std) (L : Subgroup E)
    {X : Type*} [TopologicalSpace X]
    (v : X → kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc std hr hstd (k : ℝ) L)
    (hv : ∀ (a : ArchimedeanGL.EnvelopingAlgebra K r) (C : Set E), IsCompact C →
      ∀ x₀ : X, ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝 x₀, ∀ y ∈ C,
        ‖envelopingDerivative p a (kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
          hsmooth hcalc std hr hstd (k : ℝ) L (v x)) y -
        envelopingDerivative p a (kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
          hsmooth hcalc std hr hstd (k : ℝ) L (v x₀)) y‖ < δ) :
    Continuous v := by
  let j := kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
    hsmooth hcalc std hr hstd (k : ℝ) L
  let s (i : Fin r) := l i + borelRho r i
  let scale : ℝ := (r : ℝ) ^ (∑ w : NumberField.InfinitePlace K, w.mult)
  have hscale : 0 < scale := pow_pos (by exact_mod_cast hr) _
  let W (y : E) := RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) std
    (π₀ y) ^ (k : ℝ)
  have hW (y : E) : 0 < W y :=
    Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos K _ std hr _) _
  obtain ⟨M, hM, hweight⟩ := (exists_iwasawaWeight_mul_le_height_pow K r s).choose_spec
  let B := M * iwasawaWeight K r s 1 * scale ^ k
  have hB : 0 < B := mul_pos (mul_pos hM (iwasawaWeight_pos K r s 1)) (pow_pos hscale _)
  have hbound (y : E) : iwasawaWeight K r s (p y) ≤ B * W y := by
    have h := hweight 1 (p y)
    dsimp only [W, B]
    rw [Real.rpow_natCast, RepresentationGrowth.adelicSourceNorm_standard,
      adelicHomeomorph_linearSchemeProjection]
    simpa only [s, kpSectionGrowthExponent, one_mul, AdelicMatrixHeight.height_eq_scalar_mul_sourceNorm,
      mul_pow, ← mul_assoc, scale] using h
  obtain ⟨C, hC, hrep⟩ := exists_kpEisensteinSections_compact_control D c hOpen hπ hA σ hσ hl
  have hp := kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
  have hcov : IsCoveringMap π₀ := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).isCoveringMap
  apply continuous_induced_rng.mpr
  apply continuous_of_weightedDerivative
  intro a
  let e := GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc
  let b := e a
  let T := weightedDerivativeCLM hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L hcov a
  let F (z : kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc std hr hstd (k : ℝ) L) :=
    envelopingDerivative p b (j z)
  have hF (z : kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc std hr hstd (k : ℝ) L) :
      F z ∈ 𝒮 :=
    kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ b z.property
  have hT (z : kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc std hr hstd (k : ℝ) L)
      (y : E) : T z.val y = F z y * ((W y : ℝ) : ℂ)⁻¹ := by
    dsimp only [T, F, W]
    rw [weightedDerivativeCLM_apply, weightedDerivative_apply]
    have h := envelopingDerivative_toFun p hsmooth hcalc std 1 hr hstd (k : ℝ) L hp b z.val y
    change envelopingDerivative p b (j z) y = _ at h
    rw [show e.symm b = a from e.symm_apply_apply a] at h
    exact congrArg (· * _) h.symm
  have hsub (x x₀ : X) (y : E) : F (v x - v x₀) y = F (v x) y - F (v x₀) y := by
    let P := envelopingDerivativeCLM p hsmooth hcalc std 1 hr hstd (k : ℝ) L hcov b y
    have hP (z : kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω
        hsmooth hcalc std hr hstd (k : ℝ) L) : P z.val = F z y :=
      envelopingDerivativeCLM_apply p hsmooth hcalc std 1 hr hstd (k : ℝ) L hp hcov b y z.val
    simp only [← hP, Submodule.coe_sub, map_sub]
  change Continuous (fun x => T (v x).val)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε₀ hε₀
  let ε₁ := ε₀ / (2 * B)
  have hε₁ : 0 < ε₁ := by
    dsimp only [ε₁]
    positivity
  filter_upwards [hv b C hC x₀ ε₁ hε₁] with x hx
  rw [dist_eq_norm, ← map_sub]
  let z := v x - v x₀
  change ‖T z.val‖ < ε₀
  refine (lp.norm_le_of_forall_le (mul_nonneg hB.le hε₁.le) fun y => ?_).trans_lt ?_
  · obtain ⟨y₀, hy₀, hy⟩ := hrep y
    rw [hT, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hW y).le,
      ← div_eq_mul_inv, div_le_iff₀ (hW y), hy _ (hF z)]
    have hzy₀ : ‖F z y₀‖ ≤ ε₁ := by
      rw [show F z y₀ = _ from hsub x x₀ y₀]
      exact (hx y₀ hy₀).le
    rw [mul_right_comm B ε₁ (W y)]
    exact mul_le_mul (hbound y) hzy₀ (norm_nonneg _) (mul_nonneg hB.le (hW y).le)
  · dsimp only [ε₁]
    rw [← div_div, mul_div_cancel₀ _ hB.ne']
    linarith

end FixedLevel

end Langlands.KazhdanPatterson
