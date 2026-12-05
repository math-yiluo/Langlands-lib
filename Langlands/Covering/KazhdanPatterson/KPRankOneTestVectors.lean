import Langlands.Covering.KazhdanPatterson.KPRankOneWeylLifts
import Langlands.Representation.Conductor.SphericalCyclicity.Parahoric
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit
import Langlands.Covering.KazhdanPatterson.KPSimpleCongruence

/-! # Test vectors supported on the big cell near the identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Conductor (principalLevelSubgroup principalLevelOpenSubgroup)
open scoped _root_.Topology
open Conductor.UnramifiedPrincipalSeries (ord)

attribute [local instance] trivialCoefficientAction

universe u

section Matrices

variable {F : Type u} [Field F] [ValuativeRel F] {s : ℕ}

local notation "𝒱" => ValuativeRel.valuation F

omit [ValuativeRel F] in
/-- Right multiplication by a transvection adds a multiple of one column to another. -/
theorem mul_transvection_apply' (M : Matrix (Fin (s + 1)) (Fin (s + 1)) F) (p q j k : Fin (s + 1))
    (t : F) :
    (M * Matrix.transvection j k t) p q = M p q + if q = k then t * M p j else 0 := by
  by_cases h : q = k
  · subst q
    rw [Matrix.mul_transvection_apply_same, ite_eq_left rfl]
  · rw [Matrix.mul_transvection_apply_of_ne j k p q h, ite_eq_right h, add_zero]

/-- If `diag(t) · e_{ba}(y) = b · k` with `b` upper triangular and `k` in the principal congruence
    subgroup of level `N ≥ 1`, then `v(y) ≤ v(ϖ)^N`. -/
theorem valuation_le_of_diagonalUnits_mul_transvectionUnit_eq {ϖ : Fˣ}
    (hϖ : IsUniformizingElement 𝒱 ϖ) {a b : Fin (s + 1)} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (t : Fin (s + 1) → Fˣ) (y : F) {B k : GeneralLinear (s + 1) F}
    (hB : B ∈ (singletons (s + 1)).parabolic F) (hk : k ∈ principalLevelSubgroup F s N)
    (h : diagonalUnits t * transvectionUnit b a hab.ne' y = B * k) :
    𝒱 y ≤ 𝒱 (ϖ : F) ^ N := by
  classical
  have hdiag : diagonalUnits t ∈ (singletons (s + 1)).parabolic F := by
    rw [GeneralLinear.BlockShape.singletons_mem_parabolic_iff]
    intro i j hij
    rw [GeneralLinear.Iwasawa.diagonalUnits_val]
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  set M := B⁻¹ * diagonalUnits t with hM
  have hMmem : M ∈ (singletons (s + 1)).parabolic F := mul_mem (inv_mem hB) hdiag
  have hup := (GeneralLinear.BlockShape.singletons_mem_parabolic_iff F M).mp hMmem
  have hk' : k = M * transvectionUnit b a hab.ne' y := by
    rw [hM, mul_assoc, h]
    group
  have hkv := (Conductor.SphericalCyclicity.mem_principalLevelSubgroup_iff hϖ k).mp hk
  have hbb := hkv.1 b b
  have hba := hkv.1 b a
  have ebb : k.val b b = M.val b b := by
    rw [hk']
    change (M.val * Matrix.transvection b a y) b b = _
    rw [mul_transvection_apply', ite_eq_right (ne_of_gt hab), add_zero]
  have eba : k.val b a = y * M.val b b := by
    rw [hk']
    change (M.val * Matrix.transvection b a y) b a = _
    rw [mul_transvection_apply', ite_eq_left rfl, hup hab, zero_add]
  rw [ebb, Matrix.one_apply_eq] at hbb
  rw [eba, Matrix.one_apply_ne hab.ne', sub_zero] at hba
  have hlt : 𝒱 (ϖ : F) ^ N < 1 := pow_lt_one₀ zero_le hϖ.1 (by omega)
  have hunit : 𝒱 (M.val b b) = 1 := by
    have h1 : 𝒱 (M.val b b - 1) < 1 := lt_of_le_of_lt hbb hlt
    have h2 : M.val b b = (M.val b b - 1) + 1 := by ring
    rw [h2, Valuation.map_add_eq_of_lt_right, map_one]
    rwa [map_one]
  rw [map_mul, hunit, mul_one] at hba
  exact hba

end Matrices

section TestVector

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ
local notation "𝒱" => ValuativeRel.valuation F

/-- The set `B̃ · K̃_N` of the cover: products of a lift of an upper triangular matrix and a lift of
    an element of the principal congruence subgroup of level `N`. -/
def kpBorelLevelSet (N : ℕ) : Set σ.Extension :=
  {x | ∃ b ∈ kpBorel σ, ∃ k : σ.Extension, projection σ k ∈ principalLevelSubgroup F s N ∧ x = b * k}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mul_mem_kpBorelLevelSet_iff {b : σ.Extension} (hb : b ∈ kpBorel σ) (N : ℕ)
    (x : σ.Extension) : b * x ∈ kpBorelLevelSet N ↔ x ∈ kpBorelLevelSet N := by
  constructor
  · rintro ⟨b', hb', k, hk, h⟩
    exact ⟨b⁻¹ * b', mul_mem (inv_mem hb) hb', k, hk, by rw [mul_assoc, ← h]; group⟩
  · rintro ⟨b', hb', k, hk, h⟩
    exact ⟨b * b', mul_mem hb hb', k, hk, by rw [h, mul_assoc]⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mul_mem_kpBorelLevelSet_iff_right {k : σ.Extension} (N : ℕ)
    (hk : projection σ k ∈ principalLevelSubgroup F s N) (x : σ.Extension) :
    x * k ∈ kpBorelLevelSet N ↔ x ∈ kpBorelLevelSet N := by
  constructor
  · rintro ⟨b, hb, k', hk', h⟩
    refine ⟨b, hb, k' * k⁻¹, ?_, by rw [← mul_assoc, ← h]; group⟩
    rw [map_mul, map_inv]
    exact mul_mem hk' (inv_mem hk)
  · rintro ⟨b, hb, k', hk', h⟩
    refine ⟨b, hb, k' * k, ?_, by rw [h, mul_assoc]⟩
    rw [map_mul]
    exact mul_mem hk' hk

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem torus_mem_kpBorel (m : T̃) : (m : σ.Extension) ∈ kpBorel σ := by
  change projection σ m ∈ (singletons (s + 1)).parabolic F
  rw [projection_eq_diagonalUnits_torusUnits, GeneralLinear.BlockShape.singletons_mem_parabolic_iff]
  intro i j hij
  rw [GeneralLinear.Iwasawa.diagonalUnits_val]
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn hϖ in
/-- A torus element times the lower root lift `ũ⁻(y)` lies in `B̃ K̃_N` exactly when
    `v(y) ≤ v(ϖ)^N`. -/
theorem torus_mul_mem_kpBorelLevelSet_iff (i : Fin s) {N : ℕ} (hN : 1 ≤ N) (m : T̃) (y : F) :
    (m : σ.Extension) * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y ∈
        kpBorelLevelSet N ↔ 𝒱 y ≤ 𝒱 (ϖ : F) ^ N := by
  have hab : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hproj := projection_kpTransvectionPowerLift σ hn (simpleSwap_castSucc_ne_succ i).symm y
  constructor
  · rintro ⟨b, hb, k, hk, h⟩
    have h' := congrArg (projection σ) h
    rw [map_mul, map_mul, hproj, projection_eq_diagonalUnits_torusUnits] at h'
    exact valuation_le_of_diagonalUnits_mul_transvectionUnit_eq hϖ hab hN _ y hb hk h'
  · intro hy
    refine ⟨m, torus_mem_kpBorel m, _, ?_, rfl⟩
    rw [hproj]
    exact transvectionUnit_mem_principalLevelSubgroup hϖ _ hy

include hn in
/-- The lower power lift of the simple root is continuous. -/
theorem continuous_kpTransvectionPowerLift_simple_symm (i : Fin s) :
    letI := D.topology
    Continuous (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨g, hg⟩ := exists_lift_simpleSwap σ i
  have h : kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm =
      fun a => g * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a * g⁻¹ :=
    funext (kpTransvectionPowerLift_symm_eq_conj σ hg)
  rw [h]
  exact (continuous_const.mul (continuous_kpTransvectionPowerLift_simple σ hn D i)).mul
    continuous_const

include hϖ in
/-- Every neighbourhood of `0` contains the elements of valuation at most `v(ϖ)^N` for some `N`. -/
theorem exists_valuation_le_subset_of_mem_nhds_zero {U : Set F} (hU : U ∈ nhds (0 : F)) :
    ∃ N : ℕ, ∀ y : F, 𝒱 y ≤ 𝒱 (ϖ : F) ^ N → y ∈ U := by
  obtain ⟨N, hN⟩ := exists_ord_mem_of_mem_nhds_zero hϖ hU
  refine ⟨N.toNat, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · rw [hy0]
    exact mem_of_mem_nhds hU
  · have h1 : 𝒱 ((Units.mk0 y hy0 : Fˣ) : F) ≤ 𝒱 (ϖ : F) ^ ((N.toNat : ℕ) : ℤ) := by
      rw [zpow_natCast]
      exact hy
    have h2 := (valuation_le_zpow_iff hϖ (Units.mk0 y hy0) _).mp h1
    exact hN (Units.mk0 y hy0) (by omega)

include hn hϖ in
/-- **Test vectors.** For a vector `f`, there is `N₀` such that for every `N ≥ N₀` some vector
    `f_N` has scalar values `S_{f_N}(m ũ⁻(y)) = S_f(m)` if `v(y) ≤ v(ϖ)^N` and `0` otherwise, at
    every element `m` of the covered torus. -/
theorem KPPrincipalSeriesCharacter.exists_testVector (P : KPPrincipalSeriesCharacter σ D ε)
    (f : letI := D.topology; (P.principalSeries hn).obj) (i : Fin s) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ fN : (letI := D.topology; (P.principalSeries hn).obj),
      ∀ (m : T̃) (y : F),
        P.scalarValue hn fN ((m : σ.Extension) *
            kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
          if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then P.scalarValue hn f m else 0 := by
  classical
  let _ : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
  have hcont := continuous_kpTransvectionPowerLift_simple_symm hn (D := D) i
  have hmem : kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm ⁻¹' (K : Set σ.Extension)
      ∈ nhds (0 : F) := by
    apply hcont.continuousAt.preimage_mem_nhds
    have h0 : kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (0 : F) = 1 := by
      have := kpTransvectionPowerLift_simple_symm_mul σ hn i 0 0
      rw [add_zero] at this
      exact mul_eq_left.mp this
    rw [h0]
    exact K.isOpen.mem_nhds K.one_mem
  obtain ⟨N₀, hN₀⟩ := exists_valuation_le_subset_of_mem_nhds_zero hϖ hmem
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  let S : σ.Extension → ℂ := fun x => if x ∈ kpBorelLevelSet N then P.scalarValue hn f x else 0
  let KN : OpenSubgroup σ.Extension :=
    K ⊓ (principalLevelOpenSubgroup F s N).comap (projection σ) D.continuous_projection
  obtain ⟨fN, hfN⟩ := P.exists_scalarValue_eq hn S (fun u hu y => by
      have hb : u ∈ kpBorel σ := kpWhittakerSubgroup_le_kpBorel σ D hn hu
      simp only [S, mul_mem_kpBorelLevelSet_iff hb, P.scalarValue_unipotent_mul hn f hu])
    (fun a y => by
      have hb : ((a : T̃) : σ.Extension) ∈ kpBorel σ := torus_mem_kpBorel _
      simp only [S, mul_mem_kpBorelLevelSet_iff hb]
      split_ifs
      · exact P.scalarValue_mul hn f a y
      · ring)
    KN (fun k y => by
      have hk1 : (k : σ.Extension) ∈ K := k.property.1
      have hk2 : projection σ (k : σ.Extension) ∈ principalLevelSubgroup F s N := k.property.2
      simp only [S, mul_mem_kpBorelLevelSet_iff_right N hk2, hK ⟨_, hk1⟩ y])
  refine ⟨fN, fun m y => ?_⟩
  rw [hfN]
  simp only [S, torus_mul_mem_kpBorelLevelSet_iff hn hϖ i hN1 m y]
  split_ifs with hy
  · have hy' : 𝒱 y ≤ 𝒱 (ϖ : F) ^ N₀ :=
      hy.trans (pow_le_pow_right_of_le_one' hϖ.1.le (le_trans (le_max_left _ _) hN))
    exact hK ⟨_, hN₀ y hy'⟩ m
  · rfl

end TestVector

end Langlands.KazhdanPatterson
