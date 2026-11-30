import Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian

/-! # Special pairs in a central extension by a finite cyclic group -/

namespace Langlands.KazhdanPatterson

open scoped commutatorElement
open Subgroup

universe u

variable {G : Type u} [Group G]

/-- The centre of a subgroup `H`, viewed in `G`, is `H ⊓ Z_G(H)`. -/
theorem map_subtype_center (H : Subgroup G) :
    (center H).map H.subtype = H ⊓ centralizer (H : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun h hh => congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨h, hh⟩)⟩
  · rintro ⟨hxH, hx⟩
    exact ⟨⟨x, hxH⟩, Subgroup.mem_center_iff.mpr fun h => Subtype.ext (hx h h.2), rfl⟩

section CentralPreimage

variable (A : Subgroup G) [A.Normal]

/-- The preimage in `G` of the centre of `G ⧸ A`. -/
def centralPreimage : Subgroup G :=
  (center (G ⧸ A)).comap (QuotientGroup.mk' A)

/-- An element lies in the preimage of the centre of `G ⧸ A` exactly when all its commutators
lie in `A`. -/
theorem mem_centralPreimage {g : G} : g ∈ centralPreimage A ↔ ∀ x : G, ⁅x, g⁆ ∈ A := by
  rw [centralPreimage, Subgroup.mem_comap, Subgroup.mem_center_iff]
  have key : ∀ x : G, (⁅x, g⁆ ∈ A ↔
      (x : G ⧸ A) * QuotientGroup.mk' A g = QuotientGroup.mk' A g * (x : G ⧸ A)) := by
    intro x
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_commute]
    rfl
  constructor
  · intro h x
    exact (key x).mpr (h x)
  · intro h q
    induction q using QuotientGroup.induction_on with
    | H x => exact (key x).mp (h x)

end CentralPreimage

/-- Kaplan–Lapid–Zou, Definition 3.8, in the cover `G` of `G ⧸ A`. The subgroups `H` and `N`
contain `A` (they are preimages); `H` is normal of finite index; `N` maps into the centre of
`G ⧸ A` (every commutator `⁅g, n⁆` with `n ∈ N` lies in `A`); `N` centralizes `H`; and
`Z_G(H ∩ N) = NH`. -/
structure IsSpecialPair (A H N : Subgroup G) : Prop where
  le_left : A ≤ H
  normal : H.Normal
  finiteIndex : H.FiniteIndex
  le_right : A ≤ N
  commutator_mem : ∀ g : G, ∀ n ∈ N, ⁅g, n⁆ ∈ A
  le_centralizer : N ≤ centralizer (H : Set G)
  centralizer_inf : centralizer ((H ⊓ N : Subgroup G) : Set G) = N ⊔ H

variable {A H N : Subgroup G}

/-- Kaplan–Lapid–Zou, §3.3: if `(N, A)` is of Heisenberg type, then `(Z(N), N)` is a special pair
in `N`. -/
theorem IsHeisenbergType.isSpecialPair {N : Type u} [Group N] {A : Subgroup N}
    (hN : IsHeisenbergType A) : IsSpecialPair A (center N) ⊤ where
  le_left := hN.le_center
  normal := inferInstance
  finiteIndex := by
    have := hN.finite_quotient
    exact Subgroup.finiteIndex_of_finite_quotient
  le_right := le_top
  commutator_mem g n _ := hN.commutator_mem g n
  le_centralizer := by rw [Subgroup.centralizer_center]
  centralizer_inf := by rw [inf_top_eq, Subgroup.centralizer_center, top_sup_eq]

theorem IsSpecialPair.le_centralPreimage (h : IsSpecialPair A H N) [A.Normal] :
    N ≤ centralPreimage A :=
  fun n hn => (mem_centralPreimage A).mpr fun x => h.commutator_mem x n hn

/-- Kaplan–Lapid–Zou, Lemma 3.9 (1): `H ∩ N = Z(H) ∩ Z(N)`. -/
theorem IsSpecialPair.inf_eq (h : IsSpecialPair A H N) :
    H ⊓ N = (center H).map H.subtype ⊓ (center N).map N.subtype := by
  rw [map_subtype_center, map_subtype_center]
  refine le_antisymm (fun x hx => ?_) (inf_le_inf inf_le_left inf_le_left)
  exact ⟨⟨hx.1, fun y hy => h.le_centralizer hx.2 y hy⟩,
    ⟨hx.2, fun n hn => (h.le_centralizer hn x hx.1).symm⟩⟩

/-- `H ∩ N` lies in the centre of `N`. -/
theorem IsSpecialPair.inf_le_centralizer_right (h : IsSpecialPair A H N) :
    H ⊓ N ≤ centralizer (N : Set G) := by
  intro x hx n hn
  exact (h.le_centralizer hn x hx.1).symm

/-- Kaplan–Lapid–Zou, Lemma 3.9 (2): `(N, A)` is of Heisenberg type, for `A` finite cyclic and
central. -/
theorem IsSpecialPair.isHeisenbergType (h : IsSpecialPair A H N) (hAc : A ≤ center G)
    [IsCyclic A] [Finite A] : IsHeisenbergType (A.subgroupOf N) where
  le_center x hx := Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hAc hx) y)
  isCyclic := (Subgroup.subgroupOfEquivOfLe h.le_right).isCyclic.mpr ‹_›
  finite := Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe h.le_right).symm.toEquiv
  commutator_mem x y := by
    rw [Subgroup.mem_subgroupOf]
    change ⁅(x : G), (y : G)⁆ ∈ A
    exact h.commutator_mem x y y.2
  finite_quotient := by
    have := h.finiteIndex
    have hle : H.subgroupOf N ≤ center N := fun x hx => Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (h.inf_le_centralizer_right ⟨hx, x.2⟩ y y.2)
    have := Subgroup.finiteIndex_of_le hle
    infer_instance

/-- Kaplan–Lapid–Zou, Lemma 3.9 (2): `[N : Z(N)]` is a perfect square. -/
theorem IsSpecialPair.exists_index_center_eq_sq (h : IsSpecialPair A H N) (hAc : A ≤ center G)
    [IsCyclic A] [Finite A] : ∃ k : ℕ, (center N).index = k ^ 2 :=
  Langlands.KazhdanPatterson.exists_index_center_eq_sq (h.isHeisenbergType hAc)

/-- The largest candidate `N_max = Z_{p⁻¹(Z(G ⧸ A))}(H)` for the second member of a special pair
with first member `H`. -/
def maxSpecial (A H : Subgroup G) [A.Normal] : Subgroup G :=
  centralizer (H : Set G) ⊓ centralPreimage A

/-- Kaplan–Lapid–Zou, Lemma 3.9 (3): `N ≤ N_max`. -/
theorem IsSpecialPair.le_maxSpecial (h : IsSpecialPair A H N) [A.Normal] :
    N ≤ maxSpecial A H :=
  le_inf h.le_centralizer h.le_centralPreimage

/-- Kaplan–Lapid–Zou, Lemma 3.9 (3): `(H, N'')` is special for every `N ≤ N'' ≤ N_max`. -/
theorem IsSpecialPair.of_le (h : IsSpecialPair A H N) [A.Normal] {N'' : Subgroup G}
    (h₁ : N ≤ N'') (h₂ : N'' ≤ maxSpecial A H) : IsSpecialPair A H N'' where
  le_left := h.le_left
  normal := h.normal
  finiteIndex := h.finiteIndex
  le_right := h.le_right.trans h₁
  commutator_mem g n hn := (mem_centralPreimage A).mp (inf_le_right (a := centralizer (H : Set G))
    (h₂ hn)) g
  le_centralizer := h₂.trans inf_le_left
  centralizer_inf := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · calc centralizer ((H ⊓ N'' : Subgroup G) : Set G)
          ≤ centralizer ((H ⊓ N : Subgroup G) : Set G) :=
            Subgroup.centralizer_le (inf_le_inf_left H h₁)
        _ = N ⊔ H := h.centralizer_inf
        _ ≤ N'' ⊔ H := sup_le_sup_right h₁ H
    · intro n hn x hx
      exact (h₂.trans inf_le_left) hn x hx.1
    · intro y hy x hx
      exact ((h₂.trans inf_le_left) hx.2 y hy).symm

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9a): if `N ∩ H ≤ N' ≤ N`, then `Z_G(N') = Z_N(N') H`. -/
theorem IsSpecialPair.centralizer_eq (h : IsSpecialPair A H N) {N' : Subgroup G}
    (h₁ : H ⊓ N ≤ N') (h₂ : N' ≤ N) :
    centralizer (N' : Set G) = (N ⊓ centralizer (N' : Set G)) ⊔ H := by
  have hH : H ≤ centralizer (N' : Set G) :=
    Subgroup.le_centralizer_iff.mp (h₂.trans h.le_centralizer)
  have := h.normal
  refine le_antisymm (fun x hx => ?_) (sup_le inf_le_right hH)
  have hx' : x ∈ N ⊔ H := h.centralizer_inf ▸ Subgroup.centralizer_le h₁ hx
  obtain ⟨n, hn, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  have hnc : n ∈ centralizer (N' : Set G) := by
    have := (centralizer (N' : Set G)).mul_mem hx ((centralizer (N' : Set G)).inv_mem (hH hy))
    rwa [mul_inv_cancel_right] at this
  exact Subgroup.mul_mem_sup ⟨hn, hnc⟩ hy

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9b): `Z_G(Z(N)) = NH`. -/
theorem IsSpecialPair.centralizer_center_eq (h : IsSpecialPair A H N) :
    centralizer (((center N).map N.subtype : Subgroup G) : Set G) = N ⊔ H := by
  rw [map_subtype_center]
  rw [h.centralizer_eq (le_inf inf_le_right h.inf_le_centralizer_right) inf_le_left]
  congr 1
  exact inf_eq_left.mpr fun n hn x hx => (hx.2 n hn).symm

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9c): `Z_G(N) = Z(N) H`. -/
theorem IsSpecialPair.centralizer_right_eq (h : IsSpecialPair A H N) :
    centralizer (N : Set G) = (center N).map N.subtype ⊔ H := by
  rw [map_subtype_center]
  exact h.centralizer_eq inf_le_right le_rfl

end Langlands.KazhdanPatterson
