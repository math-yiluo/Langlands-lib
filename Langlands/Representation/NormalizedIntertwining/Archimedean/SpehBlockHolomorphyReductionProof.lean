import Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Proof of the reduction of MW Proposition I.10 for Speh blocks

Proof of `SpehBlockHolomorphyReductionStatement`, following Mœglin–Waldspurger (1989), §I.10,
p. 639. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The permutation moving whole segments keeps the order of the factors of each segment. -/
theorem refinedPermutation_segmentPosition_lt {m : ℕ} (n k : Fin m → ℕ)
    (τ : Equiv.Perm (Fin m)) (i : Fin m) (c₁ c₂ : Fin (k i + 1)) (h : c₁ < c₂) :
    refinedPermutation (segmentBlockShape n k)
        (fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) τ
        (segmentPosition k ⟨i, c₁⟩) <
      refinedPermutation (segmentBlockShape n k)
        (fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) τ
        (segmentPosition k ⟨i, c₂⟩) := by
  let B := segmentBlockShape n k
  let C : Geometric.BlockRefinement B :=
    fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos
  have hlt : B.flattenBlockEquiv C ⟨i, c₁⟩ < B.flattenBlockEquiv C ⟨i, c₂⟩ :=
    (B.flattenBlockEquiv_lt_iff C _ _).2 (Or.inr ⟨rfl, h⟩)
  have hle : refinedPermutation B C τ (B.flattenBlockEquiv C ⟨i, c₁⟩) ≤
      refinedPermutation B C τ (B.flattenBlockEquiv C ⟨i, c₂⟩) := by
    refine not_lt.1 fun h' => ?_
    have hm := (mem_refinedPermutationInversions_iff B C τ ⟨i, c₁⟩ ⟨i, c₂⟩).1
      ((mem_permutationInversions_iff _ _ _).2 ⟨hlt, h'⟩)
    exact lt_irrefl i ((mem_permutationInversions_iff _ _ _).1 hm).1
  exact lt_of_le_of_ne hle (fun heq => hlt.ne ((refinedPermutation B C τ).injective heq))

/-- Sorting by decreasing real part: after `Tuple.sort` of `j ↦ -Re(v_j)`, the real parts
decrease. -/
theorem re_le_of_sort {r : ℕ} (v : Fin r → ℂ) {j₁ j₂ : Fin r} (h : j₁ ≤ j₂) :
    (v (Tuple.sort (fun j => -(v j).re) j₂)).re ≤
      (v (Tuple.sort (fun j => -(v j).re) j₁)).re := by
  have hmono := Tuple.monotone_sort (fun j => -(v j).re) h
  simp only [Function.comp] at hmono
  linarith

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 1000000 in
/-- MW Proposition I.10 for Speh blocks on the segment block shape, from the two inputs. -/
theorem spehBlock_segmentBlockShape (hD : DiscreteSeriesSegmentDiagramFor F S)
    (hR : SegmentQuotientIntertwiningAtPointFor F S) (a : Fˣ) (m : ℕ) (n kk : Fin m → ℕ)
    (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t)
    (J : Blocks F (segmentBlockShape n kk))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (kk i) (n i).succ_pos rfl (-(kk i : ℝ) / 2))
    (t : Fin m → ℂ) (ht : ∀ k l : Fin m, k < l → -1 < (t k - t l).re)
    (τ : Equiv.Perm (Fin m)) :
    IsNormalizedHolomorphicAt S a (B := segmentBlockShape n kk) τ J t ∧
      ∀ A, IsNormalizedValue S a (B := segmentBlockShape n kk) τ J t A → A ≠ 0 := by
  classical
  let lamS : Fin (∑ i, (kk i + 1)) → ℂ :=
    segmentParameter kk (fun i => t i + ((-(kk i : ℝ) / 2 + (kk i : ℝ) / 2 : ℝ) : ℂ))
  let w' : Equiv.Perm (Fin (∑ i, (kk i + 1))) := Tuple.sort (fun j => -(lamS j).re)
  let σ : Equiv.Perm (Fin (∑ i, (kk i + 1))) := refinedPermutation (segmentBlockShape n kk)
    (fun i => BlockShape.uniform (kk i + 1) (n i + 1) (n i).succ_pos) τ
  have ha : ∀ j₁ j₂ : Fin (∑ i, (kk i + 1)), j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n kk) w'⁻¹ lamS j₁ -
        permutedParameter (B := segmentShape n kk) w'⁻¹ lamS j₂).re := by
    intro j₁ j₂ hj
    have hle : (lamS (w' j₂)).re ≤ (lamS (w' j₁)).re := re_le_of_sort lamS hj.le
    show -1 < (lamS (w' j₁) - lamS (w' j₂)).re
    rw [Complex.sub_re]
    linarith
  have hb : ∀ (i : Fin m) (c₁ c₂ : Fin (kk i + 1)), c₁ < c₂ →
      σ (segmentPosition kk ⟨i, c₁⟩) < σ (segmentPosition kk ⟨i, c₂⟩) :=
    fun i c₁ c₂ h => refinedPermutation_segmentPosition_lt n kk τ i c₁ c₂ h
  have hc : ∀ i j : Fin m, i < j →
      -1 < (t i + ((-(kk i : ℝ) / 2 + (kk i : ℝ) / 2 : ℝ) : ℂ) -
        (t j + ((-(kk j : ℝ) / 2 + (kk j : ℝ) / 2 : ℝ) : ℂ))).re := by
    intro i j hij
    have := ht i j hij
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at this ⊢
    linarith
  obtain ⟨E, hEchart, hEinj, hErange, hrest⟩ :=
    hD a m n kk π hπ (fun i => -(kk i : ℝ) / 2) J hJ σ w' t ha hb hc
  obtain ⟨-, -, -, h₃, -, -, hN, hval⟩ := hrest
  have hRt := hR a m n kk π hπ (fun i => -(kk i : ℝ) / 2) J hJ τ w' t E hEchart hEinj hErange hN
  refine ⟨hRt.1, fun A hA hA0 => ?_⟩
  obtain ⟨Q, hQ, hQreg⟩ := hN
  obtain ⟨P₃, hP₃, hP₃reg⟩ := h₃
  obtain ⟨-, -, hne⟩ := hval (P₃.value t) (Q.value t) ⟨P₃, hP₃, hP₃reg, rfl⟩ ⟨Q, hQ, hQreg, rfl⟩
  obtain ⟨T₁, T₂, -, hT₁, -, -, hcomm⟩ := hRt.2 A (Q.value t) hA ⟨Q, hQ, hQreg, rfl⟩
  apply hne
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := hT₁.2 f
  rw [hcomm g]
  subst hA0
  simp

/-- MW Proposition I.10 for Speh blocks, for the archimedean data `S` of `F`, from the two
inputs. -/
theorem spehBlockHolomorphyFor_of (hD : DiscreteSeriesSegmentDiagramFor F S)
    (hR : SegmentQuotientIntertwiningAtPointFor F S) : SpehBlockHolomorphyFor F S := by
  intro a N B J hJ t ht σ
  obtain ⟨len, size, pos, rfl⟩ := B
  have hJ' : ∀ k : Fin len, ∃ (d c : ℕ) (hd : 0 < d) (h : (c + 1) * d = size k)
      (δ : Block F d) (t : ℝ), δ.IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock S δ t ∧
        IsSegmentQuotient (J k) δ c hd h (-(c : ℝ) / 2) := hJ
  clear hJ
  choose d c hd h δ tt hirr hds hseg using hJ'
  obtain ⟨n, rfl⟩ : ∃ n : Fin len → ℕ, d = fun k => n k + 1 :=
    ⟨fun k => d k - 1, funext fun k => by have := hd k; show d k = d k - 1 + 1; omega⟩
  obtain rfl : size = fun k => (c k + 1) * (n k + 1) := funext fun k => (h k).symm
  exact spehBlock_segmentBlockShape hD hR a len n c δ (fun k => ⟨hirr k, tt k, hds k⟩) J hseg
    t ht σ

/-- Proof of `SpehBlockHolomorphyReductionStatement`. -/
theorem spehBlockHolomorphyReductionStatement : SpehBlockHolomorphyReductionStatement :=
  fun hD hR => ⟨spehBlockHolomorphyFor_of hD.1 hR.1, spehBlockHolomorphyFor_of hD.2 hR.2⟩

end Langlands.NormalizedIntertwining.Archimedean
