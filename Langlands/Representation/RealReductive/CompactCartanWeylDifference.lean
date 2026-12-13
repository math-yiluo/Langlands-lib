import Langlands.Representation.RealReductive.CompactCartanRegularCentralizer
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeDominance
import Langlands.Representation.RealReductive.CompactCartanTensorExpansion

/-! # The Weyl difference of a shifted dominant integral weight -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private chamberValue_ne_zero_of_isRoot from
  Langlands.Representation.RealReductive.CompactCartanRhoPairing
open private rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "C" => R.compactPositiveRoots Δ
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
local notation "W" => R.compactWeylGroup 𝔱

private theorem positive_on_compact_roots_of_simple (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (f : V →ₗ[ℝ] ℝ)
    (hs : ∀ α, IsSimpleRoot C α → 0 < f α) : ∀ α ∈ C, 0 < f α := by
  classical
  let S := R.compactPositiveRootsFinset h𝔱 hΔ
  have hmem {α : V} : α ∈ S ↔ α ∈ C := R.mem_compactPositiveRootsFinset h𝔱 hΔ
  obtain ⟨X, _, he⟩ := hΔ
  let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  have hp (α : V) (hα : α ∈ C) : 0 < p α := (he ▸ hα.1).2
  let T := S.filter fun β => ¬ 0 < f β
  by_contra! h
  obtain ⟨α, ha, hle⟩ := h
  obtain ⟨β, hb, hmin⟩ := T.exists_min_image p
    ⟨α, Finset.mem_filter.mpr ⟨hmem.mpr ha, not_lt.mpr hle⟩⟩
  obtain ⟨hb, hbad⟩ := Finset.mem_filter.mp hb
  have hpos (γ : V) (hγ : γ ∈ C) (hlt : p γ < p β) : 0 < f γ := by
    by_contra hn
    exact hlt.not_ge (hmin γ (Finset.mem_filter.mpr ⟨hmem.mpr hγ, hn⟩))
  apply hbad
  apply hs
  refine ⟨hmem.mp hb, ?_⟩
  intro γ hγ δ hδ heq
  have hγ' := hpos γ hγ (by rw [heq, map_add]; exact lt_add_of_pos_right _ (hp δ hδ))
  have hδ' := hpos δ hδ (by rw [heq, map_add]; exact lt_add_of_pos_left _ (hp γ hγ))
  exact hbad (by rw [heq, map_add]; exact add_pos hγ' hδ')

private theorem compactRho_regular [ConnectedSpace G] (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∀ α, R.IsCompactRoot 𝔱 α → α (R.corootVector 𝔱 (rho C)) ≠ 0 := by
  let f := R.rootPairingLeft (rho C)
  have hp : ∀ α ∈ C, 0 < f α := by
    apply R.positive_on_compact_roots_of_simple h𝔱 hΔ
    intro α hα
    change 0 < R.rootPairing 𝔱 α (rho C)
    rw [R.rootPairing_comm h𝔱.2]
    have he := R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot
      R.isInnerType_of_connectedSpace h𝔱 hΔ hα
    rw [R.compactCartanCorootEvaluation_apply] at he
    exact pos_of_mul_pos_right (he.symm ▸ zero_lt_one :
      0 < (2 / R.rootPairing 𝔱 α α) * R.rootPairing 𝔱 (rho C) α)
      (div_nonneg (by norm_num) (rootPairing_self_pos R h𝔱 hα.1.2.1).le)
  intro α hα hzero
  have hz : f α = 0 := by change (α _).im = 0; rw [hzero]; rfl
  obtain ⟨X, hX, rfl⟩ := hΔ
  rcases lt_or_gt_of_ne (chamberValue_ne_zero_of_isRoot R h𝔱 hX hα.1) with hn | hn
  · have hneg := (R.isCompactRoot_neg_iff h𝔱 α).mpr hα
    have := hp (-α) ⟨⟨hneg.1, by simpa using hn⟩, hneg⟩
    rw [map_neg, hz, neg_zero] at this
    exact this.false
  · exact (hp α ⟨⟨hα.1, hn⟩, hα⟩).ne' hz

variable (h𝔱 : R.IsCompactCartan 𝔱)
local notation "F" => fun n : N => R.cartanConjForms (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 n)

private theorem compactRoot_weyl (n : N) {α : V} (hα : R.IsCompactRoot 𝔱 α) :
    R.IsCompactRoot 𝔱 ((F) n α) := by
  let h := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 n
  have hk := R.mem_maximalCompact_of_compactCartan_normalizer h𝔱 n.property
  refine ⟨(R.isRoot_cartanConjForms_iff h α).mpr hα.1, ?_⟩
  intro Z hZ
  obtain ⟨Y, rfl⟩ := (R.complexAdjoint (n : G)).surjective Z
  have hy := hα.2 ((R.complexAdjoint_mem_rootSpace_conj_iff h α Y).mp hZ)
  apply R.mem_kAlgebra_iff_complexLieCartan.mpr
  change R.complexLieCartan (R.complexAdjoint (n : G) Y) = R.complexAdjoint (n : G) Y
  rw [R.complexLieCartan_adjoint, (R.mem_maximalCompact _).mp hk,
    R.mem_kAlgebra_iff_complexLieCartan.mp hy]

private theorem exists_simple_compact_inversion [ConnectedSpace G]
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (n : N) (hn : (QuotientGroup.mk n : W) ≠ 1) :
    ∃ α, IsSimpleRoot C α ∧ -((F) n α) ∈ C := by
  classical
  by_contra! h
  have hfc : (F) n '' C = C := by
    have hfin : Set.Finite C := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
      (fun _ hα => hα.2.1)
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ hfin
    · rintro _ ⟨α, hα, rfl⟩
      have hr := R.compactRoot_weyl h𝔱 n hα.2
      refine ⟨?_, hr⟩
      obtain ⟨X, hX, he⟩ := hΔ
      let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
      rw [he]
      refine ⟨hr.1, ?_⟩
      apply R.positive_on_compact_roots_of_simple h𝔱 ⟨X, hX, he⟩
        (p.comp ((F) n).toLinearMap) _ α hα
      intro β hβ
      have hb := R.compactRoot_weyl h𝔱 n hβ.1.2
      apply lt_of_le_of_ne _ (chamberValue_ne_zero_of_isRoot R h𝔱 hX hb.1).symm
      apply le_of_not_gt
      intro hlt
      have hneg := (R.isCompactRoot_neg_iff h𝔱 _).mpr hb
      exact h β hβ ⟨by rw [he]; exact ⟨hneg.1, by
        change (((F) n β) X).im < 0 at hlt
        simpa using hlt⟩, hneg⟩
    · rw [Set.ncard_image_of_injective _ ((F) n).injective]
  have hrho : (F) n (rho C) = rho C :=
    (R.rho_cartanConjForms _ C).symm.trans (congrArg rho hfc)
  apply hn
  apply R.compactWeylGroup_mk_eq_one_of_compactRegular h𝔱 hΔ (R.compactRho_regular h𝔱 hΔ)
  rw [← R.coe_cartanConjLieEquiv (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 n),
    ← R.corootVector_cartanConjForms _ h𝔱.2, hrho]

private theorem weyl_forms_mul (n m : N) (ν : V) :
    (F) (n * m) ν = (F) n ((F) m ν) := by
  ext X
  simp only [cartanConjForms_apply]
  apply congrArg ν
  apply Subtype.ext
  simp only [coe_cartanConjLieEquiv_symm, Subgroup.coe_mul, mul_inv_rev, map_mul,
    LinearEquiv.mul_apply]

section
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem weyl_forms_one (n : N) (hn : (QuotientGroup.mk n : W) = 1) (ν : V) :
    (F) n ν = ν := by
  have hi : (QuotientGroup.mk n⁻¹ : W) = 1 := by rw [QuotientGroup.mk_inv, hn, inv_one]
  rw [QuotientGroup.eq_one_iff, weylConjugation_ker] at hi
  ext X
  rw [R.cartanConjForms_apply]
  apply congrArg ν
  apply Subtype.ext
  rw [R.coe_cartanConjLieEquiv_symm, R.adjoint_eq_self_iff_commute]
  apply Langlands.LinearLieGroup.commute_of_forall_commute_exp
  intro t
  have hb := (compactCartanCharacterData R 𝔱 h𝔱).1 (t • X)
  have he := Subgroup.mem_centralizer_iff.mp hi.2 _ hb
  have h := congrArg (fun g : G => (R.toUnits g : A)) he.symm
  simp only [map_mul, Units.val_mul, R.coe_toUnits_exp] at h
  exact h
end

private theorem exists_reflection_weyl_forms [ConnectedSpace G] {α ν : V}
    (hα : R.IsCompactRoot 𝔱 α) (hν : ∀ X, (ν X).re = 0) :
    ∃ n : N, (F) n ν = R.compactCartanReflectWeight α ν := by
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
  refine ⟨⟨_, hm⟩, ?_⟩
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

private theorem exists_raising_reflection [ConnectedSpace G]
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ν : V} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν)
    (n : N) (hn : (QuotientGroup.mk n : W) ≠ 1) :
    ∃ (m : N) (β : V) (k : ℕ), β ∈ C ∧ 0 < k ∧
      (F) m (ν + rho C) = (F) n (ν + rho C) + k • β := by
  obtain ⟨α, hs, hneg⟩ := R.exists_simple_compact_inversion h𝔱 hΔ n hn
  have hI := R.isInnerType_of_connectedSpace
  have hα := hs.1.2.1
  have him (X : 𝔱) : ((ν + rho C) X).re = 0 := by
    have h := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱
      (R.isAnalyticallyIntegral_two_compactRho h𝔱 hΔ) X
    rw [two_nsmul, LinearMap.add_apply, Complex.add_re] at h
    rw [LinearMap.add_apply, Complex.add_re, R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hν.2 X]
    linarith
  obtain ⟨s, he⟩ := R.exists_reflection_weyl_forms h𝔱 hs.1.2 him
  obtain ⟨z, hz⟩ := R.exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral
    hI h𝔱 hα hν.2
  have hz0 : 0 ≤ z := by
    have h : (0 : ℝ) ≤ z := by
      rw [← hz, R.compactCartanCorootEvaluation_apply]
      exact mul_nonneg (div_nonneg (by norm_num) (rootPairing_self_pos R h𝔱 hα).le) (hν.1 α hs.1)
    exact_mod_cast h
  refine ⟨n * s, -((F) n α), z.toNat + 1, hneg, Nat.succ_pos _, ?_⟩
  rw [R.weyl_forms_mul h𝔱, he, R.compactCartanReflectWeight_apply, map_add
    (R.compactCartanCorootEvaluation α), hz,
    R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot hI h𝔱 hΔ hs,
    map_sub, map_smul, smul_neg, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,
    Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg hz0, sub_eq_add_neg]

/-- In a connected group, subtracting a compact Weyl translate of `ν + ρ_c`
from itself gives a sum of compact positive roots. A nonidentity class gives
a nonempty sum. -/
theorem exists_compactWeylDifference_connected [ConnectedSpace G]
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ν : V} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν)
    (n : N) : ∃ L : List V, (∀ α ∈ L, α ∈ C) ∧
      ν + rho C = (F) n (ν + rho C) + L.sum ∧ (L = [] → (QuotientGroup.mk n : W) = 1) := by
  classical
  let v := ν + rho C
  let act (n : N) := (F) n v
  have : Finite W := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  let := Fintype.ofFinite W
  let S := Finset.univ.image fun w : W => act (Quotient.out w)
  have hmem (m : N) : act m ∈ S := by
    let w : W := QuotientGroup.mk m
    let r : N := Quotient.out w
    have he : (QuotientGroup.mk r : W) = w := QuotientGroup.out_eq' w
    have hk : (QuotientGroup.mk (r⁻¹ * m) : W) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]; exact inv_mul_cancel w
    refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, ?_⟩
    change (F) r v = (F) m v
    calc
      _ = (F) r ((F) (r⁻¹ * m) v) := by rw [R.weyl_forms_one h𝔱 _ hk]
      _ = _ := by rw [← R.weyl_forms_mul h𝔱, mul_inv_cancel_left]
  obtain ⟨X, hX, he⟩ := hΔ
  let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  let good (m : N) := ∃ L : List V, (∀ α ∈ L, α ∈ C) ∧ v = act m + L.sum ∧
    (L = [] → (QuotientGroup.mk m : W) = 1)
  change good n
  by_contra hn
  let T := S.filter fun y => ∃ m, act m = y ∧ ¬ good m
  obtain ⟨y, hy, hmax⟩ := T.exists_max_image p
    ⟨act n, Finset.mem_filter.mpr ⟨hmem n, n, rfl, hn⟩⟩
  obtain ⟨m, rfl, hm⟩ := (Finset.mem_filter.mp hy).2
  have hne : (QuotientGroup.mk m : W) ≠ 1 := by
    intro h
    exact hm ⟨[], by simp, by simp only [act, R.weyl_forms_one h𝔱 m h, List.sum_nil, add_zero],
      fun _ => h⟩
  obtain ⟨r, β, k, hb, hk, hr⟩ := R.exists_raising_reflection h𝔱 ⟨X, hX, he⟩ hν m hne
  change act r = act m + k • β at hr
  have hgood : good r := by
    by_contra hbad
    have hle := hmax (act r) (Finset.mem_filter.mpr ⟨hmem r, r, rfl, hbad⟩)
    have hp : 0 < p β := (he ▸ hb.1).2
    rw [hr, map_add, map_nsmul, nsmul_eq_mul] at hle
    exact (lt_add_of_pos_right (p (act m)) (mul_pos (by exact_mod_cast hk) hp)).not_ge hle
  obtain ⟨L, hL, hv, -⟩ := hgood
  apply hm
  refine ⟨List.replicate k β ++ L, ?_, ?_, ?_⟩
  · intro α hα
    rcases List.mem_append.mp hα with h | h
    · exact (List.mem_replicate.mp h).2.symm ▸ hb
    · exact hL α h
  · rw [List.sum_append, List.sum_replicate, ← add_assoc, ← hr, ← hv]
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
    omega

end Langlands.RealReductive.RealReductiveGroup
