import Langlands.Endoscopy.CoTempered.JacquetBlock

/-! # The shifted string quotient over the tensor spectrum -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Filter JacquetGamma
open scoped _root_.Topology

private theorem reorder_string (q : ℝ) (Z : Multiset ℂ) (n : ℕ) (c : ℤ) (l : ℕ) (s : ℂ) :
    string (initialBlock q Z n) c l s =
      ∏ i ∈ Finset.range n, (Z.map fun z => ∏ j ∈ Finset.range l,
        blockTerm q (z * (Real.sqrt q : ℂ) ^
          (-(2 * (i : ℤ) + 1 - (n : ℤ) + c + (2 * (j : ℤ) + 1 - (l : ℤ))))) 1 s).prod := by
  unfold string initialBlock
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Multiset.prod_map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [show c + 2 * (j : ℤ) + 1 - (l : ℤ) = c + (2 * (j : ℤ) + 1 - (l : ℤ)) by ring,
    ← add_assoc]

private theorem quotient_weights (h : SegmentZetaStatement) (q : ℝ) (Z : Multiset ℂ)
    (n : ℕ) (hq : 1 < q) (hz : ∀ z ∈ Z, z ≠ 0) (c : ℤ) (l : ℕ) (hl : 0 < l) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), initialBlock q Z n c l s ≠ 0 ∧
      string (initialBlock q Z n) c l s / initialBlock q Z n c l s = raw q Z n c l s := by
  classical
  let a (i : ℕ) := 2 * (i : ℤ) + 1 - (n : ℤ) + c
  -- The support suffices for the neighborhood. Both products still use the multiset.
  have hall := (eventually_all_finset (Finset.range n)).mpr fun i _ =>
    (eventually_all_finset Z.toFinset).mpr fun z hmem =>
      h q z (a i) l hq (hz z (Multiset.mem_toFinset.mp hmem)) hl
  filter_upwards [hall] with s hs
  rw [reorder_string, initialBlock, raw]
  constructor
  · refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Ne, Multiset.prod_eq_zero_iff]
    intro he
    obtain ⟨z, hz', he'⟩ := Multiset.mem_map.mp he
    exact (hs i hi z (Multiset.mem_toFinset.mpr hz')).1 he'
  · rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Multiset.prod_map_div]
    apply congrArg Multiset.prod
    exact Multiset.map_congr rfl fun z hz' => (hs i hi z (Multiset.mem_toFinset.mpr hz')).2

/-- Multiply the single-eigenvalue comparison across the GL weights and spectrum. -/
theorem jacquetBlock : JacquetBlockStatement := by
  intro h q Z n hq hz
  have H := quotient_weights h q Z n hq hz
  refine ⟨?_, fun c l hl => (H c l hl).mono fun _ hs => hs.1,
    fun c l hl => (H c l hl).mono fun _ hs => hs.2⟩
  intro l s
  simp only [reorder_string, initialString, add_zero]

end Langlands.Endoscopy.CoTempered
