import Langlands.Representation.RealReductive.BlattnerBottomWeightStatement
import Langlands.Representation.RealReductive.CompactCartanWeylTransport
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameters

/-! # The bottom highest weight from the Blattner spectrum -/

noncomputable section

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

section
variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {P : Set (𝔱 →ₗ[ℝ] ℂ)}
local notation "V" => (𝔱 →ₗ[ℝ] ℂ)

private theorem nil_of_zero_root_sum (hP : R.IsPositiveSystem 𝔱 P)
    {L : List V} (hL : ∀ α ∈ L, α ∈ P) (hs : L.sum = 0) : L = [] := by
  obtain ⟨X, _, rfl⟩ := hP
  let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  by_contra hn
  have hp : 0 < p L.sum := by
    rw [map_list_sum]
    refine List.sum_pos _ ?_ (by simpa using hn)
    intro x hx
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hx
    exact (hL α hα).2
  rw [hs, map_zero] at hp
  exact hp.false

private theorem partitions_zero (hP : R.IsPositiveSystem 𝔱 P) {N : Set V} (hN : N ⊆ P) :
    blattnerPartitions N 0 = 1 := by
  rw [blattnerPartitions, Nat.card_eq_one_iff_unique]
  have he (m : Multiset V) (hm : ∀ α ∈ m, α ∈ N) (hs : m.sum = 0) : m = 0 := by
    have hl := nil_of_zero_root_sum R hP (L := m.toList)
      (fun α h => hN (hm α (Multiset.mem_toList.mp h)))
      (by rw [← Multiset.sum_coe, Multiset.coe_toList, hs])
    rw [← Multiset.coe_toList m, hl]; rfl
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
  exact (he _ x.property.1 x.property.2).trans (he _ y.property.1 y.property.2).symm

private theorem root_list_of_partitions_ne_zero {N : Set V} {β : V}
    (hp : blattnerPartitions N β ≠ 0) : ∃ L : List V, (∀ α ∈ L, α ∈ N) ∧ L.sum = β := by
  unfold blattnerPartitions at hp
  obtain ⟨⟨m, hm, hs⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hp)).1
  exact ⟨m.toList, fun α h => hm α (Multiset.mem_toList.mp h), by
    rw [← Multiset.sum_coe, Multiset.coe_toList, hs]⟩
end

/-- The Blattner multiplicity formula forces multiplicity one at the bottom
and positive-root support above it. -/
theorem blattnerBottomWeight : BlattnerBottomWeightStatement.{u,v,w} R := by
  classical
  intro 𝔱 h𝔱 lam hhc hreg V _ _ d hspec
  let P := R.positiveRootsOfForm 𝔱 lam
  let C := R.compactPositiveRoots P
  let N := P \ C
  let b := lam + rho P - (2 : ℝ) • rho C
  let U := R.compactCartanHighestWeightSpace C d
  let W := R.compactWeylGroup 𝔱
  let M := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  have hd := compactCartanCharacterData R 𝔱 h𝔱
  have hP : R.IsPositiveSystem 𝔱 P := hd.2.2.2.1 lam hreg
  have hb : R.IsCompactCartanDominantIntegralWeight 𝔱 P b := by
    have hi := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm h𝔱
      (compactCartanCharacterData R) (compactCartanRootNegation R) hreg hhc
    have h := R.isCompactCartanDominantIntegralWeight_via_identityComponent h𝔱 hP
      (fun _ h => h.2.le) hi (fun α _ hα => hreg α hα.1)
    simpa only [compactCartanLowestKTypeWeight, two_nsmul, two_smul, b, C] using h
  have hshift : b + rho C = lam + (rho P - rho C) := by dsimp only [b]; rw [two_smul]; abel
  obtain ⟨act, sgn, ha, hmult⟩ := hspec
  have hrep (n : M) := ha n (hd.2.1 n n.property) (hd.2.1 _ (M.inv_mem n.property))
  have h1 : act 1 (b + rho C) = b + rho C ∧ sgn 1 = 1 := by
    obtain ⟨ha1, hs1⟩ := hrep 1
    have he : (QuotientGroup.mk (1 : M) : W) = 1 := rfl
    rw [he] at ha1 hs1
    constructor
    · rw [ha1]
      ext X
      rw [R.weylAct_apply]
      apply congrArg (b + rho C)
      apply Subtype.ext
      simp
    · have hid : (R.adjoint ((1 : M) : G)).toLinearMap.restrict (hd.2.1 _ (1 : M).property) =
          LinearMap.id := by
        ext X
        simp
      rw [hid, LinearMap.det_id] at hs1
      exact_mod_cast hs1
  let part (ν : 𝔱 →ₗ[ℝ] ℂ) (s : W) :=
    blattnerPartitions N (act s (ν + rho C) - (lam + (rho P - rho C)))
  have support (ν : 𝔱 →ₗ[ℝ] ℂ) (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 P ν)
      (s : W) (hp : part ν s ≠ 0) : ∃ L : List (𝔱 →ₗ[ℝ] ℂ),
        (∀ α ∈ L, α ∈ P) ∧ ν = b + L.sum ∧ (L = [] → s = 1) := by
    obtain ⟨L, hL, hs⟩ := root_list_of_partitions_ne_zero R hp
    let n : M := Quotient.out s
    have he : (QuotientGroup.mk n : W) = s := QuotientGroup.out_eq' s
    obtain ⟨K, hK, hk, hnil⟩ := R.exists_compactWeylDifference h𝔱 hP hν n
      (hd.2.1 _ (M.inv_mem n.property))
    rw [← (hrep n).1, he] at hk
    rw [he] at hnil
    refine ⟨L ++ K, ?_, ?_, fun h => hnil (List.append_eq_nil_iff.mp h).2⟩
    · intro α hα
      exact (List.mem_append.mp hα).elim (fun h => (hL α h).1) (fun h => (hK α h).1)
    · apply add_right_cancel (b := rho C)
      rw [hk, List.sum_append, hs, ← hshift]
      abel
  constructor
  · have hm : (Module.finrank ℂ (U b) : ℤ) = ∑ᶠ s : W, sgn s * (part b s : ℤ) :=
      (hmult b).2.2 hb
    have hp : part b 1 = 1 := by
      dsimp only [part]
      rw [h1.1, hshift, sub_self]
      exact partitions_zero R hP Set.sdiff_subset
    have hz (s : W) (hne : s ≠ 1) : part b s = 0 := by
      by_contra h
      obtain ⟨L, hL, he, hk⟩ := support b hb s h
      exact hne (hk (nil_of_zero_root_sum R hP hL (add_left_cancel (he.symm.trans (add_zero b).symm))))
    rw [finsum_eq_single _ 1 (fun s hs => by rw [hz s hs, Nat.cast_zero, mul_zero]),
      hp, h1.2, Nat.cast_one, mul_one] at hm
    exact_mod_cast hm
  · intro ν hν
    obtain ⟨hfd, hzero, hm⟩ := hmult ν
    have hdom := of_not_not fun h => hν (hzero h)
    have hp : 0 < Module.finrank ℂ (U ν) := by
      obtain ⟨x, hx, hn⟩ := (U ν).ne_bot_iff.mp hν
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, fun h => hn (congrArg Subtype.val h)⟩
    have hex : ∃ s : W, part ν s ≠ 0 := by
      by_contra! h
      have he : (Module.finrank ℂ (U ν) : ℤ) = ∑ᶠ s : W, sgn s * (part ν s : ℤ) := hm hdom
      rw [finsum_eq_zero_of_forall_eq_zero (fun s => by rw [h s, Nat.cast_zero, mul_zero])] at he
      exact hp.ne' (by exact_mod_cast he)
    obtain ⟨s, hs⟩ := hex
    obtain ⟨L, hL, he, -⟩ := support ν hdom s hs
    exact ⟨L, hL, he⟩

end Langlands.RealReductive
