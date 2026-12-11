import Langlands.Analysis.Local.CompactOpenIndexHaarProof

/-! # Haar measure of a compact section multiplied by kernel subgroups -/

noncomputable section

namespace Langlands.Haar

open Function MeasureTheory Set
open scoped ENNReal Pointwise

variable {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Group D] (p : G →* D)

/-- Multiply a subset of a kernel subgroup by a section of the group map. -/
def kernelSectionProduct (C : Set G) (J : Subgroup p.ker) : Set G :=
  (Subtype.val '' (J : Set p.ker)) * C

private theorem relIndex_mul_measure_kernelSectionProduct
    (μ : Measure G) [μ.IsMulLeftInvariant] {C : Set G} (hC : IsCompact C)
    (hi : InjOn p C) {J K : Subgroup p.ker}
    (hJ : IsOpen (J : Set p.ker)) (hK : IsCompact (K : Set p.ker)) (hJK : J ≤ K) :
    (J.relIndex K : ℝ≥0∞) * μ (kernelSectionProduct p C J) =
      μ (kernelSectionProduct p C K) := by
  let J₀ := J.subgroupOf K
  let : J₀.FiniteIndex := finiteIndex_subgroupOf_compact_open K J hK hJ
  obtain ⟨s, hs, -⟩ := J₀.exists_isComplement_left 1
  let : Finite s := hs.finite_left_iff.mpr inferInstance
  let m (x : K × C) : G := x.1.val.val * x.2.val
  have hm : Injective m := by
    intro x y heq
    have hk (k : K) : p k.val.val = 1 := k.val.property
    have hc : x.2.val = y.2.val := hi x.2.property y.2.property (by
      simpa only [m, map_mul, hk, one_mul] using congrArg p heq)
    exact Prod.ext (Subtype.ext (Subtype.ext (mul_right_cancel (by
      simpa only [m, hc] using heq)))) (Subtype.ext hc)
  let A (t : s) : Set G := (t.val.val.val : G) • kernelSectionProduct p C J
  have ht (t : s) : m '' ((t.val • (J₀ : Set K)) ×ˢ (univ : Set C)) = A t := by
    ext u
    constructor
    · rintro ⟨⟨_, z⟩, ⟨⟨j, hj, rfl⟩, _⟩, rfl⟩
      exact ⟨j.val.val * z.val, Set.mul_mem_mul ⟨j.val, hj, rfl⟩ z.property,
        (mul_assoc _ _ _).symm⟩
    · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, z, hz, rfl⟩, rfl⟩
      let j' : K := ⟨j, hJK hj⟩
      exact ⟨(t.val * j', ⟨z, hz⟩), ⟨smul_mem_smul_set (show j' ∈ J₀ from hj), mem_univ _⟩,
        mul_assoc _ _ _⟩
  have huv : m '' (univ : Set (K × C)) = kernelSectionProduct p C K := by
    ext u
    constructor
    · rintro ⟨⟨k, z⟩, _, rfl⟩
      exact Set.mul_mem_mul ⟨k.val, k.property, rfl⟩ z.property
    · rintro ⟨_, ⟨k, hk, rfl⟩, z, hz, rfl⟩
      exact ⟨(⟨k, hk⟩, ⟨z, hz⟩), mem_univ _, rfl⟩
  have hcover : (⋃ t : s, t.val • (J₀ : Set K)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ s * (J₀ : Set K) := hs.mul_eq.symm ▸ mem_univ x
    obtain ⟨t, hts, j, hj, rfl⟩ := Set.mem_mul.mp hx
    exact mem_iUnion.mpr ⟨⟨t, hts⟩, smul_mem_smul_set hj⟩
  have hu : (⋃ t : s, A t) = kernelSectionProduct p C K := by
    simp_rw [← ht]
    rw [← image_iUnion, ← iUnion_prod_const, hcover, univ_prod_univ, huv]
  have hd : Pairwise (Disjoint on A) := by
    intro u v huv
    change Disjoint (A u) (A v)
    rw [← ht, ← ht]
    exact disjoint_image_of_injective hm
      (disjoint_prod.mpr (.inl
        (hs.pairwiseDisjoint_smul u.property v.property (Subtype.val_injective.ne huv))))
  have hJc : IsCompact (J : Set p.ker) :=
    hK.of_isClosed_subset (J.isClosed_of_isOpen hJ) hJK
  have hmeas (t : s) : MeasurableSet (A t) :=
    ((hJc.image continuous_subtype_val).mul hC).measurableSet.const_smul _
  change (J₀.index : ℝ≥0∞) * μ (kernelSectionProduct p C J) = _
  calc
    _ = ∑' t : s, μ (A t) := by simp [A, measure_smul, hs.encard_left]
    _ = μ (⋃ t : s, A t) := (measure_iUnion hd hmeas).symm
    _ = _ := congrArg μ hu

variable [MeasurableSpace p.ker] [BorelSpace p.ker]

/-- With the section fixed, the ambient mass of the product is proportional
to the kernel mass of the compact open subgroup. -/
theorem measure_kernelSectionProduct_cross
    (μ : Measure G) [μ.IsMulLeftInvariant] (η : Measure p.ker) [η.IsMulLeftInvariant]
    {C : Set G} (hC : IsCompact C) (hi : InjOn p C) (J K : Subgroup p.ker)
    (hJc : IsCompact (J : Set p.ker)) (hJo : IsOpen (J : Set p.ker))
    (hKc : IsCompact (K : Set p.ker)) (hKo : IsOpen (K : Set p.ker)) :
    μ (kernelSectionProduct p C J) * η K = μ (kernelSectionProduct p C K) * η J := by
  let L := J ⊓ K
  have hLo : IsOpen (L : Set p.ker) := hJo.inter hKo
  rw [← relIndex_mul_measure_kernelSectionProduct p μ hC hi hLo hJc inf_le_left,
    ← relIndex_mul_measure_kernelSectionProduct p μ hC hi hLo hKc inf_le_right,
    ← relIndex_mul_measure η J L hJc hJo hLo inf_le_left,
    ← relIndex_mul_measure η K L hKc hKo hLo inf_le_right]
  ac_rfl

end Langlands.Haar
