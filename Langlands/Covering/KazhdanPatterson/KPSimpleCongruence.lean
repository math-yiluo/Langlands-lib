import Langlands.Covering.KazhdanPatterson.KPSimpleCompositeBruhat
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Conductor.SphericalCyclicity.Parahoric
import Langlands.ClassFieldTheory.Global.LocalPowerIndex
import Langlands.Covering.KazhdanPatterson.CoverPrincipalLevel
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesQuotientJacquetProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesGeometry
import Langlands.Group.GL.LowerTriangularQuotientCell

/-! # Principal congruence subgroups and the big cell of a simple root -/

noncomputable section

open scoped NNReal Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection upperUnipotent)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (transvectionUnit transvectionUnit_val lt_of_succ ne_of_succ)
open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_sectionMap)
open Matrix

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Valuations and the residue-normalized absolute value -/

section Valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x
local notation "𝒱" => ValuativeRel.valuation F

theorem residueAbs_lt_of_valuation_lt {x y : F} (h : 𝒱 x < 𝒱 y) : ‖x‖ₐ < ‖y‖ₐ := by
  have hq : (1 : ℝ≥0) < (LocalField.residueCardinality F : ℝ≥0) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  change (WithZeroMulInt.toNNReal hq.ne_zero
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (𝒱 x)) : ℝ) <
    (WithZeroMulInt.toNNReal hq.ne_zero
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (𝒱 y)) : ℝ)
  exact NNReal.coe_lt_coe.mpr ((WithZeroMulInt.toNNReal_strictMono hq)
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono h))

/-- The valuation and the residue-normalized absolute value induce the same order. -/
theorem valuation_le_iff_residueAbs_le {x y : F} : 𝒱 x ≤ 𝒱 y ↔ ‖x‖ₐ ≤ ‖y‖ₐ :=
  ⟨residueAbs_le_of_valuation_le, fun h => not_lt.mp fun h' =>
    (not_lt.mpr h) (residueAbs_lt_of_valuation_lt h')⟩

variable {ϖ : Fˣ}
  (hϖ : Langlands.GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
include hϖ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A nonzero element of valuation at most one has the valuation of a natural power of a
uniformizing element. -/
theorem exists_valuation_eq_pow {x : F} (hx : x ≠ 0) (h1 : 𝒱 x ≤ 1) :
    ∃ e : ℕ, 𝒱 x = 𝒱 (ϖ : F) ^ e := by
  have h2 : ∀ x : F, x ≠ 0 → ∃ m : ℤ, 𝒱 x = 𝒱 (ϖ : F) ^ m := hϖ.2
  obtain ⟨m, hm⟩ := h2 x hx
  have hanti := zpow_right_strictAnti₀
    (GeneralLinear.Iwasawa.valuation_pos 𝒱 ϖ) hϖ.1
  have hm0 : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    have h : 𝒱 (ϖ : F) ^ (0 : ℤ) < 𝒱 (ϖ : F) ^ m := hanti hneg
    rw [zpow_zero, ← hm] at h
    exact absurd h1 (not_le.mpr h)
  refine ⟨m.toNat, ?_⟩
  rw [hm, ← zpow_natCast, Int.toNat_of_nonneg hm0]

/-- Elements close enough to `1` are `n`-th powers (Hensel's lemma). -/
theorem exists_pow_eq_of_valuation_sub_one_le {n : ℕ} (hn : (n : F) ≠ 0) :
    ∃ M₁ : ℕ, ∀ M, M₁ ≤ M → ∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M →
      ∃ w : Fˣ, (w : F) ^ n = x := by
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  have hϖ1 : 𝒱 (ϖ : F) ≤ 1 := hϖ.1.le
  have hN : ((n : F) ^ 2 * ϖ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn) ϖ.ne_zero
  have hNle : 𝒱 ((n : F) ^ 2 * ϖ) ≤ 1 := by
    rw [map_mul, map_pow]
    have hn1 : 𝒱 (n : F) ≤ 1 :=
      (Valuation.mem_integer_iff _ _).mp (natCast_mem (ValuativeRel.valuation F).integer n)
    exact mul_le_one' (pow_le_one₀ zero_le hn1) hϖ1
  obtain ⟨M₁, hM₁⟩ := exists_valuation_eq_pow hϖ hN hNle
  refine ⟨M₁ + 1, fun M hM x hx => ?_⟩
  have hx' : 𝒱 (x - 1) ≤ 𝒱 ((n : F) ^ 2 * ϖ) := by
    rw [hM₁]
    exact hx.trans (pow_le_pow_right_of_le_one' hϖ1 (by omega))
  let O := (ValuativeRel.valuation F).integer
  have hcO : (ϖ : F) ∈ O := (Valuation.mem_integer_iff _ _).mpr hϖ1
  let c : O := ⟨ϖ, hcO⟩
  have hc : c ∈ IsLocalRing.maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have h1 := (Valuation.integer.integers 𝒱).one_of_isUnit h
    exact absurd h1 hϖ.1.ne
  have htO : (x - 1) / ((n : F) ^ 2 * ϖ) ∈ O := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hx' zero_le
  let t : O := ⟨_, htO⟩
  have := GaloisCohomology.Local.isAdicComplete_integer F
  obtain ⟨z, hz⟩ := ClassFieldTheory.Global.exists_one_add_mul_mul_pow_eq
    (IsLocalRing.maximalIdeal O) n hn0 c hc t
  have hzF : (1 + (n : F) * ϖ * (z : F)) ^ n = x := by
    have h := congrArg Subtype.val hz
    push_cast at h
    rw [h]
    change 1 + (n : F) ^ 2 * ϖ * ((x - 1) / ((n : F) ^ 2 * ϖ)) = x
    field_simp
    ring
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg, map_one] at hx
    exact absurd hx (not_le.mpr (pow_lt_one₀ zero_le hϖ.1 (by omega)))
  have hw : 1 + (n : F) * ϖ * (z : F) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at hzF
    exact hx0 hzF.symm
  exact ⟨Units.mk0 _ hw, hzF⟩

end Valuation

/-! ### Row `k'` of a product with an upper triangular matrix -/

section Matrix

variable {F : Type u} [Field F] {m : ℕ} {k k' : Fin (m + 1)}

/-- The `(k', k)` entry of `β (1 + t E_{k' k}) (1 + s E_{k k'})` when `β_{k' k} = 0`. -/
theorem mul_transvection_mul_transvection_apply_left (hkk : k ≠ k')
    (β : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hβ : β k' k = 0) (t s : F) :
    (β * transvection k' k t * transvection k k' s) k' k = β k' k' * t := by
  rw [mul_transvection_apply_of_ne k k' k' k hkk, mul_transvection_apply_same, hβ, zero_add,
    mul_comm]

/-- The `(k', k')` entry of `β (1 + t E_{k' k}) (1 + s E_{k k'})` when `β_{k' k} = 0`. -/
theorem mul_transvection_mul_transvection_apply_diag (hkk : k ≠ k')
    (β : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hβ : β k' k = 0) (t s : F) :
    (β * transvection k' k t * transvection k k' s) k' k' = β k' k' * (1 + t * s) := by
  rw [mul_transvection_apply_same, mul_transvection_apply_of_ne k' k k' k' hkk.symm,
    mul_transvection_apply_same, hβ]
  ring

end Matrix

/-! ### Transvections in principal congruence subgroups -/

section Level

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : Langlands.GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "𝒱" => ValuativeRel.valuation F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
/-- A transvection with small entry lies in the principal congruence subgroup. -/
theorem transvectionUnit_mem_principalLevelSubgroup {m M : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    {c : F} (hc : 𝒱 c ≤ 𝒱 (ϖ : F) ^ M) :
    GeneralLinear.transvectionUnit i j hij c ∈ Conductor.principalLevelSubgroup F m M := by
  have key : ∀ c' : F, 𝒱 c' ≤ 𝒱 (ϖ : F) ^ M → ∀ a b : Fin (m + 1),
      𝒱 (transvection i j c' a b - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b) ≤
        𝒱 (ϖ : F) ^ M := by
    intro c' hc' a b
    simp only [transvection, Matrix.add_apply, add_sub_cancel_left, Matrix.single_apply]
    split_ifs
    · exact hc'
    · rw [map_zero]
      exact zero_le
  rw [Conductor.SphericalCyclicity.mem_principalLevelSubgroup_iff hϖ]
  refine ⟨key c hc, ?_⟩
  have hc' : 𝒱 (-c) ≤ 𝒱 (ϖ : F) ^ M := by rwa [Valuation.map_neg]
  exact key (-c) hc'

end Level

/-! ### The big cell of a simple root at a principal level -/

section Cell

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "𝒱" => ValuativeRel.valuation F

theorem kpStandardUnipotent_empty :
    kpStandardUnipotent σ D hn (∅ : Finset (Fin (m + 1 - 1))) = kpWhittakerSubgroup σ D hn := by
  unfold kpStandardUnipotent kpWhittakerSubgroup
  rw [kpRootShape_empty]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpStandardLevi_empty :
    kpStandardLevi σ (∅ : Finset (Fin (m + 1 - 1))) = leviPreimage (singletons (m + 1)) σ := by
  unfold kpStandardLevi
  rw [kpRootShape_empty]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The covered diagonal torus lies in the lifted upper triangular group. -/
theorem leviPreimage_le_kpBorel :
    leviPreimage (singletons (m + 1)) σ ≤ kpBorel σ :=
  fun _ hx => BlockShape.leviSubgroup_le_parabolic (singletons (m + 1)) F hx

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem isUpperTriangular_of_mem_kpBorel {x : σ.Extension} (hx : x ∈ kpBorel σ) :
    (projection σ x).val.IsUpperTriangular :=
  (BlockShape.singletons_mem_parabolic_iff F _).mp hx

/-- The covered diagonal torus normalizes the lifted upper unipotent group. -/
theorem conj_mem_kpWhittakerSubgroup {a u : σ.Extension}
    (ha : a ∈ leviPreimage (singletons (m + 1)) σ) (hu : u ∈ kpWhittakerSubgroup σ D hn) :
    a * u * a⁻¹ ∈ kpWhittakerSubgroup σ D hn :=
  (Subgroup.mem_normalizer_iff.mp
    ((@ClosedSemidirect.Triple.normalizes σ.Extension _ D.topology
      (kpParabolicTriple σ D hn (singletons (m + 1)))) ha) u).mp hu

/-- The covered diagonal torus meets the lifted upper unipotent group trivially. -/
theorem eq_one_of_mem_leviPreimage_of_mem_kpWhittakerSubgroup {u : σ.Extension}
    (h₁ : u ∈ leviPreimage (singletons (m + 1)) σ) (h₂ : u ∈ kpWhittakerSubgroup σ D hn) :
    u = 1 := by
  have h := @ClosedSemidirect.Triple.intersection σ.Extension _ D.topology
    (kpParabolicTriple σ D hn (singletons (m + 1)))
  have hu : u ∈ (⊥ : Subgroup σ.Extension) := h ▸ ⟨h₁, h₂⟩
  exact Subgroup.mem_bot.mp hu

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- The lower transvection `1 + c E_{k' k}` lies in the opposite radical of the Borel subgroup. -/
theorem transvectionUnit_mem_oppositeUnipotentSubgroup (c : F) :
    GeneralLinear.transvectionUnit k' k (ne_of_succ hk).symm c ∈
      (kpRootShape (m + 1) (∅ : Finset (Fin (m + 1 - 1)))).oppositeUnipotentSubgroup F := by
  rw [kpRootShape_empty, BlockShape.mem_oppositeUnipotentSubgroup_iff,
    BlockShape.mem_oppositeParabolic_iff]
  refine ⟨fun i j a b hij => ?_, fun i a b => ?_⟩
  · rw [BlockShape.singletons_index, BlockShape.singletons_index]
    change transvection k' k c i j = 0
    have hij' : i ≠ j := ne_of_lt hij
    simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hij', zero_add,
      Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd (lt_of_succ hk) (not_lt.mpr hij.le)
    · rfl
  · obtain rfl : a = b := Subsingleton.elim a b
    rw [BlockShape.singletons_index]
    simp only [↓reduceIte]
    change transvection k' k c i i = 1
    simp only [transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, h'⟩ := h
      exact absurd h' (ne_of_succ hk)
    · rw [add_zero]

include hk in
/-- The splitting of the opposite radical agrees with the canonical lift on the lower root
group. -/
theorem kpOppositeBlockSplitting_transvectionUnit (c : F) :
    kpOppositeBlockSplitting σ hn (∅ : Finset (Fin (m + 1 - 1)))
        ⟨_, transvectionUnit_mem_oppositeUnipotentSubgroup hk c⟩ =
      kpCanonicalRootLift σ (ne_of_succ hk).symm c := by
  let j : Multiplicative F →*
      (kpRootShape (m + 1) (∅ : Finset (Fin (m + 1 - 1)))).oppositeUnipotentSubgroup F :=
    { toFun := fun a => ⟨_, transvectionUnit_mem_oppositeUnipotentSubgroup hk a.toAdd⟩
      map_one' := Subtype.ext (Units.ext (transvection_zero _ _))
      map_mul' := fun a b => Subtype.ext (Units.ext
        (transvection_mul_transvection_same _ _ (ne_of_succ hk).symm _ _).symm) }
  refine (kpCanonicalRootLift_eq_of_hom σ hn (ne_of_succ hk).symm
    ((kpOppositeBlockSplitting σ hn ∅).comp j) (fun a => ?_) c).symm
  exact projection_kpOppositeBlockSplitting σ hn ∅ _

variable {ϖ : Fˣ}
  (hϖ : Langlands.GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

include hk hϖ in
/-- At a good level `M`, the canonical lower root lifts with entry of valuation at most
`v(ϖ)^M` lie in the lifted principal congruence subgroup. -/
theorem kpCanonicalRootLift_mem_kpLevelSubgroup {M : ℕ} (hlev : IsKPGoodLevel σ D hn M) {c : F}
    (hc : 𝒱 c ≤ 𝒱 (ϖ : F) ^ M) :
    kpCanonicalRootLift σ (ne_of_succ hk).symm c ∈ kpLevelSubgroup σ D M := by
  have h := (IsKPGoodLevel.mem_inf_opposite_iff σ D hn hlev ∅
    (kpCanonicalRootLift σ (ne_of_succ hk).symm c)).mpr
    ⟨⟨_, transvectionUnit_mem_oppositeUnipotentSubgroup hk c⟩,
      transvectionUnit_mem_principalLevelSubgroup hϖ (ne_of_succ hk).symm hc,
      kpOppositeBlockSplitting_transvectionUnit hn hk c⟩
  exact h.1

end Cell

/-! ### The set `Ñ Ω V` and the big cell of a simple root -/

section CellSet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "𝒱" => ValuativeRel.valuation F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An upper triangular element of the opposite radical of the Borel subgroup is the identity. -/
theorem eq_one_of_mem_oppositeUnipotentSubgroup_of_isUpperTriangular
    {g : GeneralLinear (m + 1) F}
    (hg : g ∈ (kpRootShape (m + 1) (∅ : Finset (Fin (m + 1 - 1)))).oppositeUnipotentSubgroup F)
    (hU : g.val.IsUpperTriangular) : g = 1 := by
  rw [kpRootShape_empty] at hg
  have hL := GeneralLinear.singletons_oppositeUnipotentSubgroup_le_lowerTriangular hg
  have hd := (((singletons (m + 1)).mem_oppositeUnipotentSubgroup_iff F g).mp hg).2
  refine Units.ext ((GeneralLinear.matrix_eq_one_of_triangular hU hL fun i => ?_).trans
    Units.val_one.symm)
  have h := hd i 0 0
  rw [BlockShape.singletons_index] at h
  simpa using h

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The set `Ñ Ω V` of products `u b v` of an element `u` of the lifted upper unipotent group,
an element `b` of the inducing subgroup of the covered torus and an element `v` of `V`. -/
def cellSet (V : Set σ.Extension) : Set σ.Extension :=
  {y | ∃ u ∈ kpWhittakerSubgroup σ D hn, ∃ b : P.subgroup, ∃ v ∈ V,
    y = u * ((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * v}

variable {ϖ : Fˣ}
  (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

include hϖ hA hσ in
/-- Let `M` be a level at which every `x` with `v(x - 1) ≤ v(ϖ)^M` is an `n`-th power. An element
of the covered torus in `V_M` lies in the inducing subgroup: its diagonal entries are `n`-th powers,
so it is a central element times the section at an `n`-th power. -/
theorem mem_subgroup_of_mem_kpLevelSubgroup {M : ℕ}
    (hM : ∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M → ∃ w : Fˣ, (w : F) ^ n = x)
    (x : leviPreimage (singletons (m + 1)) σ) (hx : (x : σ.Extension) ∈ kpLevelSubgroup σ D M) :
    x ∈ P.subgroup := by
  obtain ⟨τ, hτ⟩ := exists_projection_eq_diagonalUnits x
  have hK := (Conductor.SphericalCyclicity.mem_principalLevelSubgroup_iff hϖ _).mp
    (projection_mem_of_mem_kpLevelSubgroup σ D hx)
  have hτ' : ∀ i, ∃ w : Fˣ, (w : F) ^ n = τ i := fun i => by
    have h := hK.1 i i
    rw [hτ, GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq] at h
    exact hM _ h
  choose w hw using hτ'
  have hdiag : projection σ x = diagonalUnits (w ^ n) := by
    rw [hτ]
    congr 1
    funext i
    apply Units.ext
    rw [Pi.pow_apply, Units.val_pow_eq_pow_val, hw]
  set z := kpTorusPowerSection σ H c n hA hσ w
  have hker : (x : σ.Extension) * ((z.val : leviPreimage _ σ) : σ.Extension)⁻¹ ∈
      Subgroup.center σ.Extension := by
    apply σ.ker_projection_le_center
    rw [MonoidHom.mem_ker, map_mul, map_inv, kpTorusPowerSection_apply_coe, projection_sectionMap,
      hdiag, mul_inv_cancel]
  have hcen : x * (z.val)⁻¹ ∈ Subgroup.center (leviPreimage (singletons (m + 1)) σ) := by
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp hker (y : σ.Extension))
  have h := P.subgroup.mul_mem (P.maximal.center_le hcen) (P.maximal.center_le z.property)
  rwa [inv_mul_cancel_right] at h

include hϖ hA hσ in
/-- At a good level whose congruence condition forces `n`-th powers, an element of the covered
torus in `Ñ Ω V_M` lies in the inducing subgroup `Ω`. -/
theorem mem_subgroup_of_mem_cellSet {M : ℕ} (hlev : IsKPGoodLevel σ D hn M)
    (hM : ∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M → ∃ w : Fˣ, (w : F) ^ n = x)
    (x : leviPreimage (singletons (m + 1)) σ)
    (hx : (x : σ.Extension) ∈ P.cellSet hn (kpLevelSubgroup σ D M)) : x ∈ P.subgroup := by
  obtain ⟨u, hu, b, v, hv, hxe⟩ := hx
  obtain ⟨l, ⟨-, hl⟩, mm, ⟨hm1, hm2⟩, w, ⟨-, hw⟩, hvf⟩ :=
    IsKPGoodLevel.factor σ D hn hlev (∅ : Finset (Fin (m + 1 - 1))) v hv
  rw [kpStandardLevi_empty] at hm2
  rw [kpStandardUnipotent_empty hn] at hw
  obtain ⟨l₀, rfl⟩ := hl
  subst hvf
  have hB : kpOppositeBlockSplitting σ hn ∅ l₀ ∈ kpBorel σ := by
    have he : kpOppositeBlockSplitting σ hn ∅ l₀ =
        ((u * ((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension))⁻¹ * x) * (mm * w)⁻¹ := by
      rw [hxe]
      group
    rw [he]
    exact (kpBorel σ).mul_mem ((kpBorel σ).mul_mem ((kpBorel σ).inv_mem
      ((kpBorel σ).mul_mem (kpWhittakerSubgroup_le_kpBorel σ D hn hu)
        (leviPreimage_le_kpBorel b.val.property))) (leviPreimage_le_kpBorel x.property))
      ((kpBorel σ).inv_mem ((kpBorel σ).mul_mem (leviPreimage_le_kpBorel hm2)
        (kpWhittakerSubgroup_le_kpBorel σ D hn hw)))
  have hl₀ : l₀ = 1 := by
    have hU := isUpperTriangular_of_mem_kpBorel hB
    rw [projection_kpOppositeBlockSplitting] at hU
    exact Subtype.ext (eq_one_of_mem_oppositeUnipotentSubgroup_of_isUpperTriangular l₀.property hU)
  subst hl₀
  rw [map_one, one_mul] at hxe
  have hmm : (⟨mm, hm2⟩ : leviPreimage (singletons (m + 1)) σ) ∈ P.subgroup :=
    P.mem_subgroup_of_mem_kpLevelSubgroup hϖ H c hA hσ hM _ hm1
  set q : leviPreimage (singletons (m + 1)) σ := (b : leviPreimage (singletons (m + 1)) σ) * ⟨mm, hm2⟩ with hq
  have hqP : q ∈ P.subgroup := P.subgroup.mul_mem b.property hmm
  have hN : (x : σ.Extension) * (q : σ.Extension)⁻¹ ∈ kpWhittakerSubgroup σ D hn := by
    have he : (x : σ.Extension) * (q : σ.Extension)⁻¹ =
        u * ((q : σ.Extension) * w * (q : σ.Extension)⁻¹) := by
      rw [hxe, hq, Subgroup.coe_mul]
      group
    rw [he]
    exact (kpWhittakerSubgroup σ D hn).mul_mem hu (conj_mem_kpWhittakerSubgroup hn q.property hw)
  have hT : (x : σ.Extension) * (q : σ.Extension)⁻¹ ∈ leviPreimage (singletons (m + 1)) σ :=
    (leviPreimage _ σ).mul_mem x.property ((leviPreimage _ σ).inv_mem q.property)
  have h1 := eq_one_of_mem_leviPreimage_of_mem_kpWhittakerSubgroup hn hT hN
  have hxq : x = q := Subtype.ext (mul_inv_eq_one.mp h1)
  rw [hxq]
  exact hqP

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val) {g : σ.Extension}
  (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))

include hϖ hA hσ hg in
/-- The big cell of a simple root at a good level: `ū̃(t) ũ(s)` lies in `Ñ Ω V_M` exactly when
`d = 1 + t s` is nonzero, `v(t / d) ≤ v(ϖ)^M`, and the middle factor `t̃(t, s)` of the Bruhat
decomposition, which then lies in the covered diagonal torus, lies in `Ω`. -/
theorem mem_cellSet_iff {M : ℕ} (hlev : IsKPGoodLevel σ D hn M)
    (hM : ∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M → ∃ w : Fˣ, (w : F) ^ n = x) (t s : F) :
    g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s ∈
        P.cellSet hn (kpLevelSubgroup σ D M) ↔
      ∃ hd : 1 + t * s ≠ 0, 𝒱 (t * (1 + t * s)⁻¹) ≤ 𝒱 (ϖ : F) ^ M ∧
        (⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ :
          leviPreimage (singletons (m + 1)) σ) ∈ P.subgroup := by
  have hbr := kpSimpleComposite_bruhat hn hk g t s
  constructor
  · rintro ⟨u, hu, b, v, hv, he⟩
    set β := projection σ (u * ((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension))⁻¹ with hβdef
    have hβU : β.val.IsUpperTriangular := isUpperTriangular_of_mem_kpBorel ((kpBorel σ).inv_mem
      ((kpBorel σ).mul_mem (kpWhittakerSubgroup_le_kpBorel σ D hn hu)
        (leviPreimage_le_kpBorel b.val.property)))
    have hβ : β.val k' k = 0 := hβU (lt_of_succ hk)
    have hv' : (projection σ v).val = β.val * transvection k' k t * transvection k k' s := by
      have hve : v = (u * ((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension))⁻¹ *
          (g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s) := by
        rw [he, inv_mul_cancel_left]
      rw [hve, inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift hn hk hg, map_mul, map_mul,
        projection_kpCanonicalRootLift σ hn, projection_kpTransvectionLift hn hk, Units.val_mul,
        Units.val_mul, ← mul_assoc]
      rfl
    have hK := (Conductor.SphericalCyclicity.mem_principalLevelSubgroup_iff hϖ _).mp
      (projection_mem_of_mem_kpLevelSubgroup σ D hv)
    have h1 := hK.1 k' k
    have h2 := hK.1 k' k'
    rw [hv', mul_transvection_mul_transvection_apply_left (ne_of_succ hk) _ hβ,
      Matrix.one_apply_ne (ne_of_succ hk).symm, sub_zero] at h1
    rw [hv', mul_transvection_mul_transvection_apply_diag (ne_of_succ hk) _ hβ,
      Matrix.one_apply_eq] at h2
    have hM0 : 𝒱 (ϖ : F) ^ M < 1 := pow_lt_one₀ zero_le hϖ.1 hlev.pos.ne'
    have hv1 : 𝒱 (β.val k' k' * (1 + t * s)) = 1 := by
      have h := Valuation.map_eq_of_sub_lt 𝒱 (h2.trans_lt (hM0.trans_eq (map_one 𝒱).symm))
      rwa [map_one] at h
    have hd : 1 + t * s ≠ 0 := by
      intro h0
      rw [h0, mul_zero, map_zero] at hv1
      exact zero_ne_one hv1
    have hβ0 : β.val k' k' ≠ 0 := by
      intro h0
      rw [h0, zero_mul, map_zero] at hv1
      exact zero_ne_one hv1
    have hval : 𝒱 (t * (1 + t * s)⁻¹) ≤ 𝒱 (ϖ : F) ^ M := by
      have he' : t * (1 + t * s)⁻¹ = (β.val k' k' * t) * (β.val k' k' * (1 + t * s))⁻¹ := by
        rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hβ0, one_mul]
      rw [he', map_mul, map_inv₀, hv1, inv_one, mul_one]
      exact h1
    refine ⟨hd, hval, ?_⟩
    apply P.mem_subgroup_of_mem_cellSet hn hϖ H c hA hσ hlev hM
    have hv'' := kpCanonicalRootLift_mem_kpLevelSubgroup hn hk hϖ hlev hval
    rw [← inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift hn hk hg] at hv''
    refine ⟨(kpTransvectionLift σ hn hk (s * (1 + t * s)⁻¹))⁻¹ * u, ?_, b,
      v * (g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g)⁻¹, ?_, ?_⟩
    · exact (kpWhittakerSubgroup σ D hn).mul_mem ((kpWhittakerSubgroup σ D hn).inv_mem
        (kpUpperUnipotentLift_mem σ D hn _)) hu
    · exact (kpLevelSubgroup σ D M).mul_mem hv ((kpLevelSubgroup σ D M).inv_mem hv'')
    · change kpSimpleCompositeTorus hn hk g t s = _
      have h3 : kpSimpleCompositeTorus hn hk g t s =
          (kpTransvectionLift σ hn hk (s * (1 + t * s)⁻¹))⁻¹ *
            (g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s) *
              (g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g)⁻¹ := by
        rw [hbr]
        group
      rw [h3, he]
      group
  · rintro ⟨hd, hval, hP⟩
    refine ⟨kpTransvectionLift σ hn hk (s * (1 + t * s)⁻¹), kpUpperUnipotentLift_mem σ D hn _,
      ⟨_, hP⟩, g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g, ?_, hbr⟩
    change _ ∈ kpLevelSubgroup σ D M
    rw [inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift hn hk hg]
    exact kpCanonicalRootLift_mem_kpLevelSubgroup hn hk hϖ hlev hval

end KPPrincipalSeriesCharacter

end CellSet

end Langlands.KazhdanPatterson
