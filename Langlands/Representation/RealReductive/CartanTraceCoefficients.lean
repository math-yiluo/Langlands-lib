import Langlands.Representation.RealReductive.CompactCartanWeylDifference
import Mathlib.LinearAlgebra.Transvection.Basic

/-! # Absolute multiplicities in an alternating expansion -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private weyl_forms_mul weyl_forms_one from
  Langlands.Representation.RealReductive.CompactCartanWeylDifference

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "C" => R.compactPositiveRoots Δ
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
local notation "W" => R.compactWeylGroup 𝔱

variable (h𝔱 : R.IsCompactCartan 𝔱)
local notation "F" => fun n : N => R.cartanConjForms (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 n)

include h𝔱 in
private theorem det_rootReflection_eq_neg_one {α : V} (hα : R.IsRoot 𝔱 α) :
    LinearMap.det (R.rootReflection 𝔱 α) = -1 := by
  let x := R.corootVector 𝔱 α
  let f := (2 / (α x).im) • (Complex.imLm.comp α)
  have he : R.rootReflection 𝔱 α = LinearMap.transvection f (-x) := by
    ext1 y
    rw [R.rootReflection_apply, LinearMap.transvection.apply, smul_neg, sub_eq_add_neg]
    rfl
  have hn : (α x).im ≠ 0 := (rootPairing_self_pos R h𝔱 hα).ne'
  rw [he, LinearMap.transvection.det, map_neg]
  change 1 + -(2 / (α x).im * (α x).im) = -1
  rw [div_mul_cancel₀ _ hn]
  norm_num

private theorem exists_trace_reflection [ConnectedSpace G] {α ν : V}
    (hα : R.IsCompactRoot 𝔱 α) (hν : ∀ X, (ν X).re = 0) :
    ∃ (n : N) (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule),
      LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) = -1 ∧
      (F) n ν = R.compactCartanReflectWeight α ν := by
  have hI := R.isInnerType_of_connectedSpace
  have hαi : R.IsImaginaryCartanRoot 𝔱 α :=
    ⟨hα.1, (compactCartanRootNegation R 𝔱 h𝔱 α hα.1).1⟩
  obtain ⟨X, Y, hXY, _⟩ := R.exists_isCompactCartanRootPlane h𝔱.1 hαi hα
  let n := R.compactCartanRootReflectionNormalizer hI h𝔱.isThetaStableCartan hαi hXY
  let hg := conjSubalgebra_eq_of_mem_normalizer hI h𝔱.isThetaStableCartan n.property
  have hn (Z : 𝔱) : R.adjoint (n : G) Z = (R.rootReflection 𝔱 α Z : R.lieAlgebra) :=
    R.adjoint_compactCartanRootReflectionRepresentative h𝔱.1 hαi hXY Z
  let e := R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)
  have hid (g : G) : g ∈ Subgroup.connectedComponentOfOne G := by
    rw [connectedComponentOfOne_eq_top]; exact Subgroup.mem_top _
  have hB (g : R.zeroGroup) : g ∈ R.cartanSubgroup 𝔱 ↔ e g ∈ R.compactCartanSubgroup 𝔱 :=
    ⟨fun h => R.mem_compactCartanSubgroup.mpr ⟨hid _, R.mem_cartanSubgroup.mp h⟩,
      fun h => R.mem_cartanSubgroup.mpr (R.mem_compactCartanSubgroup.mp h).2⟩
  have hm : e n.val ∈ N := by
    refine ⟨hid _, Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro g
    obtain ⟨z, rfl⟩ := e.surjective g
    rw [← map_inv, ← map_mul, ← map_mul, ← hB, ← hB]
    exact Subgroup.mem_normalizer_iff.mp n.property z
  have hpres := (compactCartanCharacterData R 𝔱 h𝔱).2.1 _ hm
  refine ⟨⟨_, hm⟩, hpres, ?_, ?_⟩
  · have heq : (R.adjoint (e n.val)).toLinearMap.restrict hpres = R.rootReflection 𝔱 α :=
      LinearMap.ext fun Z => Subtype.ext (hn Z)
    rw [heq, R.det_rootReflection_eq_neg_one h𝔱 hα.1]
  ext Z
  rw [R.cartanConjForms_apply]
  have he : (R.cartanConjLieEquiv
      (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 ⟨_, hm⟩)).symm Z =
      cartanAdjointInv hg Z := Subtype.ext (R.coe_cartanConjLieEquiv_symm _ Z)
  rw [he, cartanAdjointInv_eq_rootReflection hI h𝔱.isThetaStableCartan
    (rootPairing_self_pos R h𝔱 hα.1).ne' hn, R.rootReflection_apply, map_sub, map_smul,
    R.compactCartanReflectWeight_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  apply congrArg ((ν Z) - ·)
  apply Complex.ext
  · simp [Complex.real_smul, Complex.mul_re, hν, hαi.2]
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, R.compactCartanCorootEvaluation_apply, rootPairing]
    ring

private theorem finite_trace_orbit [ConnectedSpace G] (ν : V) :
    (Set.range fun n : N => (F) n ν).Finite := by
  have : Finite W := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  apply (Set.finite_range fun w : W => (F) (Quotient.out w) ν).subset
  rintro _ ⟨m, rfl⟩
  let w : W := QuotientGroup.mk m
  let r : N := Quotient.out w
  have he : (QuotientGroup.mk r : W) = w := QuotientGroup.out_eq' w
  have hk : (QuotientGroup.mk (r⁻¹ * m) : W) = 1 := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]; exact inv_mul_cancel w
  refine ⟨w, ?_⟩
  change (F) r ν = (F) m ν
  calc
    _ = (F) r ((F) (r⁻¹ * m) ν) := by rw [weyl_forms_one R h𝔱 _ hk]
    _ = _ := by rw [← weyl_forms_mul R h𝔱, mul_inv_cancel_left]

/- An alternating family adds without cancellation at each weight if it
adds without cancellation at the dominant integral weights. -/
include h𝔱 in
set_option maxHeartbeats 800000 in
theorem hasSum_compactTraceCoefficients [ConnectedSpace G] (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {I : Type w} (c : I → V → ℂ) (m : V → ℂ)
    (hc0 : ∀ i ν, ¬ R.IsAnalyticallyIntegral 𝔱 ν → c i ν = 0)
    (hm0 : ∀ ν, ¬ R.IsAnalyticallyIntegral 𝔱 ν → m ν = 0)
    (hc : ∀ i α, IsSimpleRoot C α → ∀ ν, R.IsAnalyticallyIntegral 𝔱 ν →
      c i (R.compactCartanReflectWeight α (ν + rho C) - rho C) = -c i ν)
    (hm : ∀ (n : N)
        (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
        (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱) (ν : V),
      m (R.weylAct 𝔱 n hn' (ν + rho C) - rho C) =
        ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) * m ν)
    (hdom : ∀ ν, R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν →
      HasSum (fun i => c i ν) (m ν) ∧ HasSum (fun i => ‖c i ν‖) ‖m ν‖)
    (ν : V) : HasSum (fun i => c i ν) (m ν) ∧ HasSum (fun i => ‖c i ν‖) ‖m ν‖ := by
  classical
  let good (μ : V) := HasSum (fun i => c i μ) (m μ) ∧ HasSum (fun i => ‖c i μ‖) ‖m μ‖
  have hgoodzero (μ : V) (hcμ : ∀ i, c i μ = 0) (hmμ : m μ = 0) : good μ := by
    simp only [good, hcμ, hmμ, norm_zero]
    exact ⟨hasSum_zero, hasSum_zero⟩
  change good ν
  by_contra hb
  obtain ⟨X, hX, he⟩ := hΔ
  have hΔ : R.IsPositiveSystem 𝔱 Δ := ⟨X, hX, he⟩
  let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  let T := (R.finite_trace_orbit h𝔱 (ν + rho C)).toFinset.filter fun y => ¬ good (y - rho C)
  have hmem (y : V) : y ∈ T ↔ (∃ n : N, (F) n (ν + rho C) = y) ∧ ¬ good (y - rho C) := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
  have ht : T.Nonempty := by
    refine ⟨ν + rho C, (hmem _).mpr ⟨⟨1, weyl_forms_one R h𝔱 1 (by simp) _⟩, ?_⟩⟩
    rwa [add_sub_cancel_right]
  obtain ⟨y, hy, hmax⟩ := T.exists_max_image p ht
  obtain ⟨⟨n, hn⟩, hbad⟩ := (hmem y).mp hy
  let μ := y - rho C
  have hyμ : μ + rho C = y := sub_add_cancel _ _
  have hμ : R.IsAnalyticallyIntegral 𝔱 μ := by
    by_contra h
    exact hbad (hgoodzero μ (fun i => hc0 i μ h) (hm0 μ h))
  have hnd : ¬ R.IsDominant 𝔱 C μ := fun h => hbad (hdom μ ⟨h, hμ⟩)
  have hnot := mt (R.isDominant_compactPositiveRoots_of_simple h𝔱 hΔ) hnd
  push Not at hnot
  obtain ⟨α, hs, hpair⟩ := hnot
  have hI := R.isInnerType_of_connectedSpace
  have him (Z : 𝔱) : (y Z).re = 0 := by
    have h := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱
      (R.isAnalyticallyIntegral_two_compactRho h𝔱 hΔ) Z
    rw [two_nsmul, LinearMap.add_apply, Complex.add_re] at h
    rw [← hyμ, LinearMap.add_apply, Complex.add_re, R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hμ Z]
    linarith
  obtain ⟨s, hpres, hdet, hsact⟩ := R.exists_trace_reflection h𝔱 hs.1.2 him
  let y' := R.compactCartanReflectWeight α y
  have hc' (i : I) : c i (y' - rho C) = -c i μ := by
    simpa only [hyμ] using hc i α hs μ hμ
  have hm' : m (y' - rho C) = -m μ := by
    have hinv := (compactCartanCharacterData R 𝔱 h𝔱).2.1 _ (s⁻¹).property
    have h := hm s hpres hinv μ
    rw [R.weylAct_eq_cartanConjForms _ (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 s),
      hyμ, hdet, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
    change m ((F) s y - rho C) = -m μ at h
    rwa [hsact] at h
  have hbad' : ¬ good (y' - rho C) := by
    rintro ⟨ha, hb'⟩
    apply hbad
    change good μ
    refine ⟨?_, ?_⟩
    · simpa only [hc', hm', neg_neg] using ha.neg
    · simpa only [hc', hm', norm_neg] using hb'
  have hle : p y' ≤ p y := by
    apply hmax _ ((hmem y').mpr ⟨⟨s * n, ?_⟩, hbad'⟩)
    rw [weyl_forms_mul R h𝔱, hn, hsact]
  obtain ⟨z, hz⟩ := R.exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral
    hI h𝔱 hs.1.2.1 hμ
  have hneg : z < 0 := by
    have h : (z : ℝ) < 0 := by
      rw [← hz, R.compactCartanCorootEvaluation_apply]
      exact mul_neg_of_pos_of_neg (div_pos (by norm_num) (rootPairing_self_pos R h𝔱 hs.1.2.1)) hpair
    exact_mod_cast h
  have hy' : y' = y - ((z : ℝ) + 1) • α := by
    have hyz : R.compactCartanCorootEvaluation α y = (z : ℝ) + 1 := by
      rw [← hyμ, map_add, hz, R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot hI h𝔱 hΔ hs]
    rw [show y' = _ from R.compactCartanReflectWeight_apply α y, hyz]
  have hzero : (z : ℝ) + 1 = 0 := by
    have hp : 0 < p α := (he ▸ hs.1.1).2
    rw [hy', map_sub, map_smul, smul_eq_mul] at hle
    have hl := nonneg_of_mul_nonneg_left (show 0 ≤ ((z : ℝ) + 1) * p α by linarith) hp
    have hu : z + 1 ≤ 0 := by omega
    exact le_antisymm (by exact_mod_cast hu) hl
  rw [hzero, zero_smul, sub_zero] at hy'
  simp only [hy'] at hc' hm'
  have hzero' (x : ℂ) (h : x = -x) : x = 0 := by linear_combination h / 2
  exact hbad (hgoodzero μ (fun i => hzero' _ (hc' i)) (hzero' _ hm'))

end Langlands.RealReductive.RealReductiveGroup
