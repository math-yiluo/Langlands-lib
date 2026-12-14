import Langlands.Representation.RealReductive.CompactCartanZuckermanUnitarity

/-! # Signed partition coefficients of a lowest Verma module -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

open Zuckerman Zuckerman.CochainFamily

namespace Zuckerman

variable {M : Type*} [AddCommGroup M] (ε : M → ℤ) {P : Set M}

/-- Sum over partitions of the products of the assigned signs of their parts. -/
def signedPartitions (P : Set M) (x : M) : ℤ :=
  ∑ᶠ m : Partitions P x, (m.val.map ε).prod

variable (p : M →+ ℝ) (hp : ∀ a ∈ P, 0 < p a) (hP : P.Finite)

include hp hP in
theorem signedPartitions_split (a : M) (ha : a ∈ P) (x : M) :
    signedPartitions ε P x = signedPartitions ε (P \ {a}) x +
      ε a * signedPartitions ε P (x - a) := by
  classical
  let := @Fintype.ofFinite (Partitions P x) (finite_partitions p hp hP x)
  let := @Fintype.ofFinite (Partitions P (x - a)) (finite_partitions p hp hP (x - a))
  let := @Fintype.ofFinite (Partitions (P \ {a}) x) (finite_partitions p
    (fun b hb => hp b hb.1) (hP.subset Set.sdiff_subset) x)
  simp only [signedPartitions, finsum_eq_sum_of_fintype]
  rw [← Equiv.sum_comp (partitionSplit a ha x), Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  change ((a ::ₘ m.val).map ε).prod = _
  rw [Multiset.map_cons, Multiset.prod_cons]

include hp hP in
theorem backwardProduct_signedPartitions (l : List M) (hl : l.Nodup)
    (hs : ∀ a ∈ l, a ∈ P) (he : ∀ a ∈ l, ε a = -1) (x : M) :
    backwardProduct id 1 (signedPartitions ε P) l x =
      signedPartitions ε (P \ {a | a ∈ l}) x := by
  induction l generalizing x with
  | nil => simp [backwardProduct]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ht := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have hu := fun b hb => he b (List.mem_cons_of_mem _ hb)
    have hset : P \ {b | b ∈ a :: l} = (P \ {b | b ∈ l}) \ {a} := by
      ext b
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons]
      tauto
    have h := signedPartitions_split ε p (P := P \ {b | b ∈ l}) (fun b h => hp b h.1)
      (hP.subset Set.sdiff_subset) a ⟨hs a (by simp), ha⟩ x
    rw [he a (by simp)] at h
    rw [backwardProduct, ih hl ht hu, ih hl ht hu, one_mul, hset, h, id_eq]
    ring

include hp hP in
theorem signedPartitions_trivial (he : ∀ a ∈ P, ε a = 1) (x : M) :
    signedPartitions ε P x = Nat.card (Partitions P x) := by
  classical
  let := @Fintype.ofFinite (Partitions P x) (finite_partitions p hp hP x)
  have h (m : Partitions P x) : (m.val.map ε).prod = 1 := by
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact he b (m.property.1 b hb)
  simp [signedPartitions, finsum_eq_sum_of_fintype, h, Nat.card_eq_fintype_card]

end Zuckerman

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : R.IsPositiveSystem 𝔱 Δ)

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "C" => R.compactPositiveRootsFinset ht hd

/-- A compact root contributes a minus sign and a noncompact root contributes a plus sign. -/
def vermaRootSign (α : W) : ℤ := by
  classical
  exact if R.IsCompactRoot 𝔱 α then -1 else 1

theorem hasVermaSignatureProduct_signedPartitions (lam : W) :
    R.HasVermaSignatureProduct ht hd lam (fun χ =>
      signedPartitions R.vermaRootSign Δ (χ - (lam + rho Δ))) := by
  classical
  intro χ
  obtain ⟨X₀, _, hΔ⟩ := id hd
  let p : (W) →+ ℝ := { toFun := fun γ => (γ X₀).im, map_zero' := rfl, map_add' _ _ := rfl }
  have hp : ∀ γ ∈ Δ, 0 < p γ := by rw [hΔ]; exact fun _ hγ => hγ.2
  have hfin : Δ.Finite := (R.positiveRootsFinset ht hd).finite_toSet.subset
    fun _ hγ => (R.mem_positiveRootsFinset ht hd).mpr hγ
  let β : C → W := Subtype.val
  let l := (Finset.univ : Finset C).toList
  have hl : (l.map β).Nodup := List.Nodup.map Subtype.val_injective (Finset.nodup_toList _)
  have hc : {a | a ∈ l.map β} = R.compactPositiveRoots Δ := by
    ext a
    simp only [Set.mem_ofPred, List.mem_map, l, Finset.mem_toList, Finset.mem_univ, true_and, β]
    rw [← R.mem_compactPositiveRootsFinset ht hd]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.property, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  have hm (a) (ha : a ∈ l.map β) : a ∈ R.compactPositiveRoots Δ := by rw [← hc]; exact ha
  have h := backwardProduct_signedPartitions R.vermaRootSign p hp hfin _ hl
    (fun a ha => (hm a ha).1) (fun a ha => by simp [vermaRootSign, (hm a ha).2])
    (χ - (lam + rho Δ))
  rw [hc, backwardProduct_map] at h
  rw [backwardProduct_translate β 1 (signedPartitions R.vermaRootSign Δ) (lam + rho Δ)]
  refine h.trans (signedPartitions_trivial _ p (fun a ha => hp a ha.1)
    (hfin.subset Set.sdiff_subset) ?_ _)
  intro a ha
  have hn : ¬R.IsCompactRoot 𝔱 a := fun h => ha.2 ⟨ha.1, h⟩
  simp [vermaRootSign, hn]

end RealReductiveGroup
end Langlands.RealReductive
