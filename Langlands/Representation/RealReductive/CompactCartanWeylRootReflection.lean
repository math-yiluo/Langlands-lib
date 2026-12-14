import Langlands.Representation.RealReductive.CompactCartanWeylLinearAction
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Simple reflection induction on the compact Weyl quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private positive_on_compact_roots_of_simple exists_simple_compact_inversion from
  Langlands.Representation.RealReductive.CompactCartanWeylDifference

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
local notation "W" => R.compactWeylGroup 𝔱
local notation "act" => R.compactWeylOnWeights h𝔱

/-- The compact Weyl action preserves the root pairing on weights. -/
theorem rootPairing_compactWeylOnWeights (s : W) (μ ν : V) :
    R.rootPairing 𝔱 (act s μ) (act s ν) = R.rootPairing 𝔱 μ ν := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective s
  rw [R.compactWeylOnWeights_mk_apply, R.compactWeylOnWeights_mk_apply,
    R.rootPairing_cartanConjForms _ h𝔱.2]

include h𝔱 in
theorem det_rootReflection {α : V} (hα : R.IsRoot 𝔱 α) :
    LinearMap.det (R.rootReflection 𝔱 α) = -1 := by
  classical
  let B := Module.finBasis ℝ 𝔱
  let v := R.corootVector 𝔱 α
  let f := (2 / R.rootPairing 𝔱 α α) • (Complex.imLm.comp α)
  have he : f v = 2 := by
    change 2 / R.rootPairing 𝔱 α α * R.rootPairing 𝔱 α α = 2
    exact div_mul_cancel₀ _ (rootPairing_self_pos R h𝔱 hα).ne'
  have hlin : R.rootReflection 𝔱 α = LinearMap.id - f.smulRight v := by
    apply LinearMap.ext
    intro X
    rw [R.rootReflection_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
    rfl
  have hdot : (f ∘ B) ⬝ᵥ (B.repr v) = 2 := by
    conv_rhs => rw [← he, ← B.sum_repr v]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, Function.comp_apply, mul_comm]
  rw [hlin, ← LinearMap.det_toMatrix B, map_sub, LinearMap.toMatrix_id,
    LinearMap.toMatrix_smulRight, Matrix.vecMulVec_eq Unit, Matrix.det_one_sub_mul_comm,
    Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.replicateRow_mul_replicateCol_apply, hdot]
  norm_num

variable [ConnectedSpace G]

private theorem exists_compactReflectionClass {α : V} (hα : R.IsCompactRoot 𝔱 α) :
    ∃ s : W, R.compactWeylOnCartan h𝔱 s = R.rootReflection 𝔱 α ∧
      ∀ ν : V, (∀ X, (ν X).re = 0) → act s ν = R.compactCartanReflectWeight α ν := by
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
  let m : N := ⟨_, hm⟩
  refine ⟨QuotientGroup.mk m, ?_, ?_⟩
  · rw [R.compactWeylOnCartan_mk h𝔱 m ((compactCartanCharacterData R 𝔱 h𝔱).2.1 _ m.property)]
    exact LinearMap.ext fun Z => Subtype.ext (hn Z)
  intro ν hν
  rw [R.compactWeylOnWeights_mk_apply]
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

/-- A class implementing a compact root reflection on the real Cartan. -/
def compactReflectionClass {α : V} (hα : R.IsCompactRoot 𝔱 α) : W :=
  (R.exists_compactReflectionClass h𝔱 hα).choose

theorem compactWeylSign_reflection {α : V} (hα : R.IsCompactRoot 𝔱 α) :
    R.compactWeylSign h𝔱 (R.compactReflectionClass h𝔱 hα) = -1 := by
  apply Int.cast_injective (α := ℝ)
  rw [R.compactWeylSign_cast, compactReflectionClass,
    (R.exists_compactReflectionClass h𝔱 hα).choose_spec.1, R.det_rootReflection h𝔱 hα.1]
  norm_num

theorem compactWeylOnWeights_reflection {α : V} (hα : R.IsCompactRoot 𝔱 α)
    {ν : V} (hν : ∀ X, (ν X).re = 0) :
    act (R.compactReflectionClass h𝔱 hα) ν = R.compactCartanReflectWeight α ν :=
  (R.exists_compactReflectionClass h𝔱 hα).choose_spec.2 ν hν

variable {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
local notation "C" => R.compactPositiveRoots Δ

include hΔ in
private theorem exists_left_ascent (s : W) (hs : s ≠ 1) :
    ∃ (α : V) (ha : IsSimpleRoot C α) (c : ℝ), 0 < c ∧
      act (R.compactReflectionClass h𝔱 ha.1.2 * s) (rho C) = act s (rho C) + c • α := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective s⁻¹
  obtain ⟨α, ha, hneg⟩ := exists_simple_compact_inversion R h𝔱 hΔ n (by rwa [hn, inv_ne_one])
  rw [← R.compactWeylOnWeights_mk_apply, hn] at hneg
  have hp : ∀ β ∈ C, 0 < R.rootPairingLeft (rho C) β := by
    apply positive_on_compact_roots_of_simple R h𝔱 hΔ
    intro β hβ
    change 0 < R.rootPairing 𝔱 β (rho C)
    rw [R.rootPairing_comm h𝔱.2]
    have he := R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot
      R.isInnerType_of_connectedSpace h𝔱 hΔ hβ
    rw [R.compactCartanCorootEvaluation_apply] at he
    exact pos_of_mul_pos_right (he.symm ▸ zero_lt_one :
      0 < (2 / R.rootPairing 𝔱 β β) * R.rootPairing 𝔱 (rho C) β)
      (div_nonneg (by norm_num) (rootPairing_self_pos R h𝔱 hβ.1.2.1).le)
  have hlt := hp _ hneg
  rw [map_neg, neg_pos] at hlt
  have hpair : R.rootPairing 𝔱 (act s (rho C)) α < 0 := by
    rw [R.rootPairing_comm h𝔱.2, ← R.rootPairing_compactWeylOnWeights h𝔱 s⁻¹,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    exact hlt
  have hi (X : 𝔱) : (act s (rho C) X).re = 0 := by
    let Y := R.compactWeylOnCartan h𝔱 s⁻¹ X
    have h := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱
      (R.isAnalyticallyIntegral_two_compactRho h𝔱 hΔ) Y
    rw [two_nsmul, LinearMap.add_apply, Complex.add_re] at h
    change ((rho C) Y).re = 0
    linarith
  refine ⟨α, ha, -(R.compactCartanCorootEvaluation α (act s (rho C))), ?_, ?_⟩
  · rw [neg_pos, R.compactCartanCorootEvaluation_apply]
    exact mul_neg_of_pos_of_neg (div_pos (by norm_num) (rootPairing_self_pos R h𝔱 ha.1.2.1)) hpair
  · rw [map_mul, Module.End.mul_apply, R.compactWeylOnWeights_reflection h𝔱 _ hi,
      R.compactCartanReflectWeight_apply, neg_smul, sub_eq_add_neg]

include hΔ in
/-- Induction by multiplying on the left by simple compact reflections. -/
theorem compactWeyl_induction (P : W → Prop) (h1 : P 1)
    (hstep : ∀ s α (ha : IsSimpleRoot C α), P (R.compactReflectionClass h𝔱 ha.1.2 * s) → P s)
    (s : W) : P s := by
  classical
  by_contra hs
  have : Finite W := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  let := Fintype.ofFinite W
  obtain ⟨X, _, hd⟩ := id hΔ
  let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  let S := Finset.univ.filter fun u => ¬ P u
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image (fun u => p (act u (rho C)))
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hbad := (Finset.mem_filter.mp hu).2
  obtain ⟨α, ha, c, hc, he⟩ := R.exists_left_ascent h𝔱 hΔ u (fun h => hbad (h.symm ▸ h1))
  have hm := hmax (R.compactReflectionClass h𝔱 ha.1.2 * u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hbad (hstep u α ha h)⟩)
  rw [he, map_add, map_smul, smul_eq_mul] at hm
  have hp : 0 < p α := (hd ▸ ha.1.1).2
  exact (not_lt_of_ge hm) (lt_add_of_pos_right _ (mul_pos hc hp))

end Langlands.RealReductive.RealReductiveGroup
