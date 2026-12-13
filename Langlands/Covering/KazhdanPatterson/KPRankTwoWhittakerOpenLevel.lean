import Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTestSections
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTensorLaws

/-! # Openness of the lifted Whittaker levels -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open KTheory (placeCompletion)
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open scoped Classical NumberField

attribute [local instance] trivialCoefficientAction

/-- A subgroup projecting over a neighbourhood of one is open when powers are
open at one downstairs and the central kernel is killed by that exponent. -/
theorem isOpen_of_projection_mem_nhds_one {E G : Type*} [Group E] [Group G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]
    {π : E →* G} (hπ : IsLocalHomeomorph π) {n : ℕ} (hpow : PowerMapOpenAtOne G n)
    (hc : π.ker ≤ Subgroup.center E) (hk : ∀ z ∈ π.ker, z ^ n = 1)
    (H : Subgroup E) (hH : π '' (H : Set E) ∈ 𝓝 1) : IsOpen (H : Set E) := by
  obtain ⟨c, h1, he⟩ := hπ 1
  have ht := c.map_source h1
  rw [← he, map_one] at ht
  have hi := c.continuousAt_symm ht
  have hci : c.symm 1 = 1 := by
    have h := c.left_inv h1
    rwa [← he, map_one] at h
  have hN : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ c.source, π x = g → x ∈ H := by
    rw [← show Filter.map (fun g : G => g ^ n) (𝓝 1) = 𝓝 1 from hpow, eventually_map]
    have hp : Tendsto (fun g : G => c.symm g ^ n) (𝓝 1) (𝓝 1) := by
      simpa only [hci, one_pow] using hi.tendsto.pow n
    filter_upwards [hH, c.open_target.mem_nhds ht, hp (c.open_source.mem_nhds h1)]
      with g hg hgt hgpow x hx hxe
    obtain ⟨y, hy, rfl⟩ := hg
    have hπy : π (c.symm (π y)) = π y := by
      have h := c.right_inv hgt
      rw [← he] at h
      exact h
    have hxy : x = c.symm (π y) ^ n := by
      apply c.injOn hx hgpow
      rw [← he, hxe, map_pow, hπy]
    let z := c.symm (π y) * y⁻¹
    have hz : z ∈ π.ker := by simp [z, MonoidHom.mem_ker, hπy]
    have hcomm : Commute z y := (Subgroup.mem_center_iff.mp (hc hz) y).symm
    rw [hxy, show c.symm (π y) = z * y by simp [z], hcomm.mul_pow, hk z hz, one_mul]
    exact H.pow_mem hy n
  have hπ1 : Tendsto π (𝓝 1) (𝓝 1) := by simpa using hπ.continuous.continuousAt (x := 1) |>.tendsto
  apply H.isOpen_of_mem_nhds (g := 1)
  filter_upwards [hπ1.eventually hN, c.open_source.mem_nhds h1] with x hx hx'
  exact hx x hx' rfl

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {S : Finset (FinitePlace K)} (L : KPRankTwoWhittakerLevels D S)

local notation "O" => kpNumberFieldIntegralRings (K := K)

set_option maxHeartbeats 600000 in
theorem isOpen_kpRankTwoWhittakerLocalLevel
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥)
    (hI : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
      x ∈ L.idealAt v ↔ ∃ a ∈ 𝔄, ∃ z : O (.inl v.val),
        (x : placeCompletion K (.inl v.val)) =
          algebraMap K (placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z)
    (v : FinitePlace K) : IsOpen (KPRankTwoWhittakerLevels.localLevel D L v : Set (D.localCocycle (.inl v)).Extension) := by
  let C := D.localCocycle (.inl v)
  apply isOpen_of_projection_mem_nhds_one (hπ (.inl v))
    (WeilHilbertSymbol.kpFinitePlace_powerMapOpenAtOne (n := n) (r := 2) v)
    C.ker_projection_le_center (C.ker_projection_pow n hA)
  have hO := isOpen_kpNumberFieldIntegralRings (K := K) (.inl v)
  by_cases hv : v ∈ S
  · let w : {v : FinitePlace K // v ∈ S} := ⟨v, hv⟩
    have hIo : IsOpen (L.idealAt w : Set (O (.inl v))) := by
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔄
      let b := algebraMap K (placeCompletion K (.inl v)) ((a : 𝓞 K) : K)
      have hb : b ≠ 0 := (map_ne_zero (algebraMap K _)).mpr (by exact_mod_cast ha0)
      have he : Continuous fun x : O (.inl v) => b⁻¹ * x.val := continuous_const.mul continuous_subtype_val
      apply (L.idealAt w).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      have hn : (0 : O (.inl v)) ∈ (fun x : O (.inl v) => b⁻¹ * x.val) ⁻¹' (O (.inl v) : Set _) := by
        simp
      filter_upwards [(hO.preimage he).mem_nhds hn] with x hx
      exact (hI w x).mpr ⟨a, ha, ⟨_, hx⟩, (mul_inv_cancel_left₀ hb x.val).symm⟩
    have hL := Langlands.Conductor.isOpen_principalCongruenceSubgroup (O (.inl v)) 1
      (L.idealAt w) hO hIo
    refine mem_of_superset (hL.mem_nhds (Subgroup.one_mem _)) ?_
    intro x hx
    rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_left hv]
    exact ⟨L.splitAt w ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, L.projection_splitAt w ⟨x, hx⟩⟩
  · have hL := GeneralLinearGroup.isOpen_integralSubgroup (Fin 2) _ hO
    refine mem_of_superset (hL.mem_nhds (Subgroup.one_mem _)) ?_
    intro x hx
    rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hv]
    have h := WeilHilbertSymbol.integralSubgroup_le_adelicTameLinearLevel (r := 2) v
      (L.tameAway v hv) hx
    exact ⟨D.levelLift (.inl v) ⟨x, h⟩, ⟨⟨x, h⟩, rfl⟩, rfl⟩

/-- The factorwise right invariance at the open finite levels gives finite
level of the genuine restricted tensor. -/
theorem hasFiniteLevel_restrictedTensor_of_kpRankTwoWhittakerLevels
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hL : ∀ v, IsOpen (KPRankTwoWhittakerLevels.localLevel D L v :
      Set (D.localCocycle (.inl v)).Extension))
    {ε : rootsOfUnity n K →* ℂˣ} {P : ∀ v, (D.localCocycle v).Extension → ℂ}
    (hP : D.IsGenuineLocalFactors ε P)
    (hr : ∀ v : FinitePlace K, IsRightInvariantUnder
      (KPRankTwoWhittakerLevels.localLevel D L v) (P (.inl v))) :
    letI := D.adelicTopology
    HasFiniteLevel (kpNumberFieldAdelicProjection D) (D.restrictedTensor P) := by
  have hex : ∀ v, ∃ N : Set (D.localCocycle v).Extension, IsOpen N ∧ 1 ∈ N ∧
      (∀ w : FinitePlace K, v = .inl w → w ∉ S → (D.liftedLevel v : Set (D.localCocycle v).Extension) ⊆ N) ∧
      ∀ g, ∀ k ∈ N, (∀ w : NumberField.InfinitePlace K, v = .inr w → k.right = 1) →
        P v (g * k) = P v g := by
    rintro (v | w)
    · refine ⟨KPRankTwoWhittakerLevels.localLevel D L v, hL v, Subgroup.one_mem _, ?_,
        fun g k hk _ => hr v k hk g⟩
      rintro u he hu
      obtain rfl := Sum.inl.inj he
      rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hu]
    · obtain ⟨c, h1, he⟩ := hπ (.inr w) 1
      refine ⟨c.source, c.open_source, h1, by simp, ?_⟩
      intro g k hk h
      have heq : k = 1 := by
        apply c.injOn hk h1
        rw [← he, map_one]
        exact h w rfl
      rw [heq, mul_one]
  choose N hNo hN1 hN hrN using hex
  refine IsGenuineLocalFactors.hasFiniteLevel_restrictedTensor D hOpen hP N hNo hN1 ?_ hrN
  have hfin : Set.Finite (Sum.inl '' (S : Set (FinitePlace K)) ∪
      (Set.range Sum.inr : Set (KTheory.NumberFieldPlace K))) :=
    (S.finite_toSet.image _).union (Set.finite_range _)
  filter_upwards [hfin.compl_mem_cofinite] with v hv
  cases v with
  | inl v => exact hN _ v rfl fun h => hv (Or.inl ⟨v, h, rfl⟩)
  | inr w => exact (hv (Or.inr ⟨w, rfl⟩)).elim

end Langlands.KazhdanPatterson
