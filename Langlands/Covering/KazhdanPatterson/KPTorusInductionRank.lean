import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.GroupTheory.MaximalCommutativeSubgroup
import Langlands.BushnellKutzko.CoinductionAtFiniteIndex
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.Nonarchimedean.Subgroup

/-! # The torus representation of a genuine principal series has dimension `[H̃ : Ω]` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe uF

section Center

variable {F : Type uF} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- Two elements of the diagonal Levi commute. -/
theorem singletons_levi_commute (a b : (BlockShape.singletons r).Levi F) : Commute a b := by
  have h (m : (BlockShape.singletons r).Levi F) :
      BlockShape.singletonLevi F (fun i => GeneralLinear.determinant (m i)) = m := by
    funext i
    apply Units.ext
    ext s t
    have hs : s = 0 := Subsingleton.elim _ _
    have ht : t = 0 := Subsingleton.elim _ _
    subst s
    subst t
    simp [BlockShape.singletonLevi, GeneralLinear.scalar,
      GeneralLinear.determinant, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.GeneralLinearGroup.val_det_apply]
  rw [← h a, ← h b]
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul, mul_comm]

/-- The determinant-power subgroup of the covered diagonal torus is central in the covered
torus: an element of it is a central coefficient times an `n`-th power `y ^ n`, and conjugating
`y` by a torus element changes it by a coefficient, which the `n`-th power removes. -/
theorem coveredLeviPowerSubgroup_singletons_le_center :
    coveredLeviPowerSubgroup (BlockShape.singletons r) n σ ≤
      Subgroup.center (leviPreimage (BlockShape.singletons r) σ) := by
  intro x hx
  have hx' : ∀ i, coveredLeviBlockProjection (BlockShape.singletons r) σ x i ∈
      determinantPowerSubgroup n 1 F :=
    (mem_blockPowerQuotientMap_ker_iff (BlockShape.singletons r) n
      (coveredLeviBlockProjection (BlockShape.singletons r) σ x)).mp hx
  choose a ha using fun i => (mem_determinantPowerSubgroup n 1 _).mp (hx' i)
  let h : (BlockShape.singletons r).Levi F := BlockShape.singletonLevi F a
  have hpow : h ^ n = coveredLeviBlockProjection (BlockShape.singletons r) σ x := by
    funext i
    apply Units.ext
    ext s t
    have hs : s = 0 := Subsingleton.elim _ _
    have ht : t = 0 := Subsingleton.elim _ _
    subst s
    subst t
    have hai := congrArg Units.val (ha i)
    simp only [Units.val_pow_eq_pow_val] at hai
    change ((BlockShape.singletonLevi F a ^ n) i : GeneralLinear 1 F).val 0 0 = _
    rw [← map_pow]
    simp only [BlockShape.singletonLevi_apply, GeneralLinear.scalar,
      Matrix.GeneralLinearGroup.coe_scalar, Pi.pow_apply, Units.val_pow_eq_pow_val]
    rw [hai]
    simp [GeneralLinear.determinant, Matrix.GeneralLinearGroup.val_det_apply]
  obtain ⟨y, hy⟩ := projection_surjective σ ((BlockShape.singletons r).leviEmbedding F h)
  have hyx : projection σ (y ^ n) = projection σ x.val := by
    rw [map_pow, hy, ← map_pow, hpow, leviEmbedding_coveredLeviBlockProjection]
  have hk : ∀ z ∈ (projection σ).ker, z ^ n = 1 :=
    σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  rw [Subgroup.mem_center_iff]
  intro z
  apply Subtype.ext
  change z.val * x.val = x.val * z.val
  obtain ⟨m, hm⟩ := z.property
  have hconj : (z.val * y * z.val⁻¹) ^ n = y ^ n := by
    apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center hk
    rw [map_mul, map_mul, map_inv, ← hm, hy, ← map_inv, ← map_mul, ← map_mul,
      (singletons_levi_commute m h).eq, mul_inv_cancel_right]
  have hcent : x.val * (y ^ n)⁻¹ ∈ Subgroup.center σ.Extension := by
    apply σ.ker_projection_le_center
    rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, mul_inv_cancel]
  have hzy : z.val * y ^ n = y ^ n * z.val := by
    rw [conj_pow, mul_inv_eq_iff_eq_mul] at hconj
    exact hconj
  have hc : z.val * (x.val * (y ^ n)⁻¹) = (x.val * (y ^ n)⁻¹) * z.val :=
    Subgroup.mem_center_iff.mp hcent z.val
  calc z.val * x.val = z.val * ((x.val * (y ^ n)⁻¹) * y ^ n) := by group
    _ = (z.val * (x.val * (y ^ n)⁻¹)) * y ^ n := (mul_assoc _ _ _).symm
    _ = (x.val * (y ^ n)⁻¹) * (z.val * y ^ n) := by rw [hc, mul_assoc]
    _ = (x.val * (y ^ n)⁻¹) * (y ^ n * z.val) := by rw [hzy]
    _ = x.val * z.val := by group

end Center

section Local

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ))
  (hΩ : GroupTheory.IsMaximalCommutative Ω)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hΩ in
/-- A maximal commutative subgroup of the covered torus contains its determinant-power
subgroup. -/
theorem coveredLeviPowerSubgroup_le_of_isMaximalCommutative :
    coveredLeviPowerSubgroup (BlockShape.singletons r) n σ ≤ Ω :=
  (coveredLeviPowerSubgroup_singletons_le_center σ).trans hΩ.center_le

include hn hΩ in
/-- If `(n : F) ≠ 0`, a maximal commutative subgroup of the covered torus has finite index. -/
theorem finiteIndex_of_isMaximalCommutative : Ω.FiniteIndex :=
  finiteIndex_of_coveredLeviPowerSubgroup_le (BlockShape.singletons r) n σ hn Ω
    (coveredLeviPowerSubgroup_le_of_isMaximalCommutative σ Ω hΩ)

include hn hΩ in
/-- If `(n : F) ≠ 0`, a maximal commutative subgroup of the covered torus is open for the
local splitting topology. -/
theorem isOpen_of_isMaximalCommutative :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen (Ω : Set (leviPreimage (BlockShape.singletons r) σ)) :=
  isOpen_of_coveredLeviPowerSubgroup_le (BlockShape.singletons r) n σ hn D Ω
    (coveredLeviPowerSubgroup_le_of_isMaximalCommutative σ Ω hΩ)

include hn hΩ in
/-- If `(n : F) ≠ 0`, smooth induction of a continuous character from a maximal commutative
subgroup `Ω` of the covered torus with the local splitting topology has dimension `[H̃ : Ω]`.
The inducing character has open kernel and `Ω` is open of finite index, so the entire
coinduced space is smooth. Its dimension equals the index. -/
theorem rank_smoothFunctions_of_isMaximalCommutative (ω : Ω →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology; Continuous ω) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    Module.rank ℂ (Induction.SmoothFunctions Ω (characterRepresentation ω)) = Ω.index := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : Ω.FiniteIndex := finiteIndex_of_isMaximalCommutative σ hn Ω hΩ
  have hopen : IsOpen (Ω : Set (leviPreimage (BlockShape.singletons r) σ)) :=
    isOpen_of_isMaximalCommutative σ D hn Ω hΩ
  have hker : IsOpen (ω.ker : Set Ω) := isOpen_ker_of_continuous_complex_character ω hω
  have hsmooth : IsSmooth (characterRepresentation ω) := fun v => ⟨⟨ω.ker, hker⟩, by
    rw [fixedVectors, Representation.mem_invariants]
    intro k
    change (ω k.val : ℂ) • v = v
    rw [MonoidHom.mem_ker.mp k.property, Units.val_one, one_smul]⟩
  have hall : IsSmooth (Representation.coind Ω.subtype (characterRepresentation ω)) :=
    BushnellKutzko.isSmooth_coind_of_finiteIndex (characterRepresentation ω) hopen hsmooth
  have htop : smoothVectors (Representation.coind Ω.subtype (characterRepresentation ω)) = ⊤ :=
    eq_top_iff.mpr fun f _ => hall f
  let e : Induction.SmoothFunctions Ω (characterRepresentation ω) ≃ₗ[ℂ]
      Representation.coindV Ω.subtype (characterRepresentation ω) :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  have := BushnellKutzko.finiteDimensional_coind_of_finiteIndex (characterRepresentation ω)
  rw [e.rank_eq, ← Module.finrank_eq_rank, BushnellKutzko.finrank_coind_of_finiteIndex,
    Module.finrank_self, mul_one]

end Local

end Langlands.KazhdanPatterson
