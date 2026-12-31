import Langlands.Representation.Hecke.DoubleCosetSandwich
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LatticeQuotientVolumeBound

/-! # Multiplication and quadratic relations in a compact-open Hecke corner -/

noncomputable section
namespace Langlands.Hecke.HeckeAlgebra.Corner

open MeasureTheory TestFunction HarishChandraSchwartz

universe u
variable {G : Type u} [Group G]

/-- Equality in the triangle bound on relative indices gives a factorization of
members of the intermediate subgroup. -/
theorem factor_of_relIndex_mul (A B C : Subgroup G) (hAB : A.relIndex B ≠ 0)
    (hBC : B.relIndex C ≠ 0) (h : A.relIndex C = A.relIndex B * B.relIndex C)
    (b : G) (hb : b ∈ B) : ∃ c ∈ B ⊓ C, c⁻¹ * b ∈ A := by
  have hcut : A.relIndex (B ⊓ C) ≠ 0 :=
    fun h0 => hAB (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h0)
  have hmeet : (A ⊓ B).relIndex C ≠ 0 := by
    rw [← Subgroup.relIndex_inf_mul_relIndex]
    exact mul_ne_zero hcut hBC
  have heq : A.relIndex (B ⊓ C) = A.relIndex B := by
    refine le_antisymm (Subgroup.relIndex_le_of_le_right inf_le_left hAB) ?_
    apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hBC)
    rw [← h, Subgroup.relIndex_inf_mul_relIndex]
    exact Subgroup.relIndex_le_of_le_left inf_le_left hmeet
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE A (show B ⊓ C ≤ B from inf_le_left)
  let : (A.subgroupOf B).FiniteIndex := ⟨hAB⟩
  have hsurj := ((Nat.bijective_iff_injective_and_card e).mpr ⟨e.injective, heq⟩).2
  obtain ⟨q, hq⟩ := hsurj (QuotientGroup.mk (⟨b, hb⟩ : B))
  induction q using QuotientGroup.induction_on with
  | H c =>
    rw [show e (QuotientGroup.mk c) = QuotientGroup.mk (⟨c.val, c.property.1⟩ : B) from rfl,
      QuotientGroup.eq] at hq
    exact ⟨c, c.property, hq⟩

private theorem translate_index (L : Subgroup G) (g h : G) :
    (conjSubgroup h L).relIndex (conjSubgroup g⁻¹ L) = doubleCosetIndex L (g * h) := by
  have hc : conjSubgroup (g * h) L = conjSubgroup g (conjSubgroup h L) := by
    ext x
    simp only [mem_conjSubgroup, mul_inv_rev, mul_assoc]
  have hL : conjSubgroup g (conjSubgroup g⁻¹ L) = L := by
    ext x
    simp [mem_conjSubgroup, mul_assoc]
  have hr (A B : Subgroup G) : (conjSubgroup g A).relIndex (conjSubgroup g B) = A.relIndex B := by
    unfold conjSubgroup
    rw [Subgroup.comap_equiv_eq_map_symm', Subgroup.comap_equiv_eq_map_symm']
    exact Subgroup.relIndex_map_map_of_injective A B (MulAut.conj g).injective
  rw [doubleCosetIndex, hc, ← hr (conjSubgroup h L) (conjSubgroup g⁻¹ L), hL]

/-- When the left-coset counts multiply, the product is supported on a single
  double coset. -/
theorem mem_doubleCoset_of_index_mul (L : Subgroup G) (g h : G)
    (hg : doubleCosetIndex L g ≠ 0) (hh : doubleCosetIndex L h ≠ 0)
    (hm : doubleCosetIndex L (g * h) = doubleCosetIndex L g * doubleCosetIndex L h)
    (k : G) (hk : k ∈ L) : g * k * h ∈ DoubleCoset.doubleCoset (g * h) L L := by
  have h1 : conjSubgroup (1 : G) L = L := by ext x; simp [mem_conjSubgroup]
  have hindex : L.relIndex (conjSubgroup g⁻¹ L) = doubleCosetIndex L g := by
    simpa only [h1, mul_one] using translate_index L g 1
  obtain ⟨c, hc, ha⟩ := factor_of_relIndex_mul (conjSubgroup h L) L (conjSubgroup g⁻¹ L)
    hh (by rwa [hindex]) (by
      rw [translate_index, hm, hindex]
      exact Nat.mul_comm _ _) k hk
  refine DoubleCoset.mem_doubleCoset.mpr ⟨g * c * g⁻¹, ?_, h⁻¹ * (c⁻¹ * k) * h,
    mem_conjSubgroup.mp ha, by group⟩
  simpa only [inv_inv] using! mem_conjSubgroup.mp hc.2

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]

include hK in
omit [T2Space G] in
/-- The volume ratio with the normalization used by `doubleCoset`. -/
theorem doubleCoset_volume_ratio (g : G) :
    (μ.real (doubleCosetSet K g) : ℂ) * (μ.real (K : Set G) : ℂ)⁻¹ =
      (doubleCosetIndex K.toSubgroup g : ℂ) := by
  have hμ : μ (doubleCosetSet K g) = (doubleCosetIndex K.toSubgroup g : ENNReal) * μ K :=
    measure_doubleCoset μ K.toSubgroup K.isOpen.measurableSet g
      (doubleCosetIndex_ne_zero_of_compact_open K hK g)
  have hm := compactOpen_complex_mass_ne_zero μ K hK
  unfold Measure.real at hm ⊢
  rw [hμ, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_natCast, mul_assoc, mul_inv_cancel₀ hm, mul_one]

/-- Products of standard double-coset elements for multiplicative left-coset counts. -/
theorem doubleCoset_mul_of_index_mul (g h : G)
    (hm : doubleCosetIndex K.toSubgroup (g * h) =
      doubleCosetIndex K.toSubgroup g * doubleCosetIndex K.toSubgroup h) :
    doubleCoset K hK μ g * doubleCoset K hK μ h = doubleCoset K hK μ (g * h) := by
  have hs := mem_doubleCoset_of_index_mul K.toSubgroup g h
    (doubleCosetIndex_ne_zero_of_compact_open K hK g)
    (doubleCosetIndex_ne_zero_of_compact_open K hK h) hm
  rw [doubleCoset_eq_smul_massIndicator K hK μ g, doubleCoset_eq_smul_massIndicator K hK μ h,
    doubleCoset_eq_smul_massIndicator K hK μ (g * h), smul_mul_assoc, mul_smul_comm,
    smul_smul, massIndicator_mul K hK μ (g₁ := g) (g₂ := h) hs,
    doubleCoset_volume_ratio K hK, doubleCoset_volume_ratio K hK, doubleCoset_volume_ratio K hK,
    hm, Nat.cast_mul]

/-- If the subgroup and a second double coset form a subgroup, the standard
  element of the second coset satisfies the quadratic relation at its index. -/
theorem doubleCoset_quadratic_of_subgroup (g : G) (hg : g ∉ K) (P : Subgroup G)
    (hp : (P : Set G) = (K : Set G) ∪ doubleCosetSet K g) :
    doubleCoset K hK μ g * doubleCoset K hK μ g =
      ((doubleCosetIndex K.toSubgroup g : ℂ) - 1) • doubleCoset K hK μ g +
      (doubleCosetIndex K.toSubgroup g : ℂ) • (1 : Corner μ K hK) := by
  classical
  let T := doubleCoset K hK μ g
  let f : Corner μ K hK := T + 1
  have hf (x : G) : f x = (μ.real (K : Set G) : ℂ)⁻¹ * (P : Set G).indicator (fun _ => 1) x := by
    change T x + (1 : Corner μ K hK) x = _
    rw [one_apply, hp]
    unfold T
    rw [doubleCoset_apply, ← mul_add]
    by_cases hx : x ∈ doubleCosetSet K g
    · have hx' : x ∉ K := by
        intro hKx
        have h1 : x ∈ doubleCosetSet K 1 := by rwa [doubleCosetSet_one]
        have heq := (doubleCosetSet_eq_of_mem K hx).symm.trans (doubleCosetSet_eq_of_mem K h1)
        rw [doubleCosetSet_one] at heq
        have hgK := mem_doubleCosetSet_self K g
        rw [heq] at hgK
        exact hg hgK
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hx', add_zero,
        Set.indicator_of_mem (Set.mem_union_right _ hx)]
    · by_cases hx' : x ∈ K
      · rw [Set.indicator_of_notMem hx, zero_add, Set.indicator_of_mem hx',
          Set.indicator_of_mem (Set.mem_union_left _ hx')]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', zero_add,
          Set.indicator_of_notMem (show x ∉ (K : Set G) ∪ doubleCosetSet K g from
            fun h => h.elim hx' hx)]
  have hI : ∫ y, T y ∂μ = (doubleCosetIndex K.toSubgroup g : ℂ) := by
    unfold T
    simp only [doubleCoset_apply]
    rw [integral_const_mul, integral_indicator_const _ (isOpen_doubleCosetSet K g).measurableSet,
      Complex.real_smul, mul_one, mul_comm, doubleCoset_volume_ratio K hK]
  have hT : T * f = (doubleCosetIndex K.toSubgroup g : ℂ) • f := by
    apply ext' K hK μ
    intro x
    rw [Corner.mul_apply, smul_apply, ← hI, ← integral_mul_const]
    congr 1
    funext y
    by_cases hy : y ∈ doubleCosetSet K g
    · have hyP : y ∈ P := by rw [← SetLike.mem_coe, hp]; exact Or.inr hy
      have hiff : y⁻¹ * x ∈ P ↔ x ∈ P := P.mul_mem_cancel_left (P.inv_mem hyP)
      simp only [hf, Set.indicator_apply, SetLike.mem_coe, hiff]
    · have hz : T y = 0 := by
        unfold T
        rw [doubleCoset_apply, Set.indicator_of_notMem hy, mul_zero]
      rw [hz, zero_mul, zero_mul]
  change T * T = _
  change T * (T + 1) = _ • (T + 1) at hT
  rw [mul_add, mul_one, smul_add] at hT
  rw [sub_smul, one_smul, sub_add_eq_add_sub, ← hT, add_sub_cancel_right]

end Langlands.Hecke.HeckeAlgebra.Corner
