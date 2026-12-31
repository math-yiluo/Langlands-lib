import Langlands.Endoscopy.TwistedAubert.CuspidalReversal
import Langlands.Endoscopy.CoTempered.MixedTemperedSignReduction
import Langlands.Endoscopy.CoTempered.MixedTadicLabels

/-! # Cuspidal pairs and signs for a single mixed rectangle -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Endoscopy.Classification Langlands.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence PadicField.TopologicalData SegmentCenter
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
open TwistedAubert
open scoped Classical
set_option maxHeartbeats 2500000

/-- Keep the common unitary datum and the sides explicit in `rowLabel_shape`. -/
theorem shape_rectangles (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))
    (h₀ : IsSupercuspidalCorrespondence _ c₀) {a : ℕ}
    {A : ARep nonarchimedean (weilSubgroup F E) a} (s : Shape A) :
    ∃ (ρ : (fieldData F E).CuspidalDatum.{max u l,u}) (b : ℕ) (hb : 0 < b),
      ρ.IsUnitary ∧ rowLabel c₀ A = tadicMultisegment ρ 2 b hb ∧
        rowLabel c₀ (swapRep A) = tadicMultisegment ρ b 2 (by decide) := by
  obtain ⟨X, hX⟩ := s.baseBlock
  have hb : rowLabel c₀ s.base = {X.seg c₀} := by
    rw [rowLabel, artinLabel_congr c₀ _ X.rep X.pos (fun w b => hX _ _ _), X.label]
  have hc : HasCenter (X.seg c₀) 0 :=
    rowLabel_center c₀ h₀ s.base s.pos s.tempered _ (by rw [hb]; exact Multiset.mem_singleton_self _)
  obtain ⟨ρ, hρ, hΓ⟩ := SpehPair.exists_unitary_of_hasCenter_zero hc
  have hsrc : rowLabel c₀ A = spehSegmentMultisegment (X.seg c₀) 2 := s.rowLabel_source c₀ h₀ hb
  have htgt : rowLabel c₀ (swapRep A) =
      ∑ j : Fin (X.m + 1), {((X.withSpecial 1).seg c₀).twist ((j : ℕ) + -(1 / 2))} := by
    rw [rowLabel, artinLabel_sum c₀ _ (d := fun _ => (X.withSpecial 1).rank)
      (fun j : Fin (X.m + 1) => twistL (artinPower F E ((j : ℕ) + -(1 / 2))) (X.withSpecial 1).rep)
      (fun _ => (X.withSpecial 1).pos)]
    · exact Finset.sum_congr rfl fun j _ => artinLabel_twist_block c₀ h₀ _ _
    · intro w b
      change Matrix.trace (A.val ((w, (artinNorm F E).diagonal w), b)).val = _
      rw [s.trace, hX, X.trace_diagonal]
      change X.weilTrace w * _ * Matrix.trace (b : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_twistL_artinPower, ArtinBlock.trace_withSpecial_one]
      have hp : (artinPower F E ((j : ℕ) + -(1 / 2)) w : ℂ) * ((artinNorm F E).half w : ℂ) =
          (artinPower F E ((j : ℕ) : ℝ) w : ℂ) := by
        change (((artinNorm F E).norm w ^ (((j : ℕ) : ℝ) + -(1 / 2)) : ℝ) : ℂ) *
          ((Real.sqrt ((artinNorm F E).norm w) : ℝ) : ℂ) =
            (((artinNorm F E).norm w ^ ((j : ℕ) : ℝ) : ℝ) : ℂ)
        rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add ((artinNorm F E).positive w)]
        norm_num
      rw [← hp]
      ring
  rw [hsrc, htgt]
  let R : TadicRectangle.{u, max u l} (fieldData F E) := ⟨ρ, hρ, 2, X.m.succPNat⟩
  have h1 : spehSegmentMultisegment (X.seg c₀) 2 = R.multisegment := by
    rw [hΓ]
    exact spehSegments_multiset ρ _ 2 _
  have h2 : ∑ j : Fin (X.m + 1), {((X.withSpecial 1).seg c₀).twist ((j : ℕ) + -(1 / 2))} =
      R.transpose.multisegment := by
    change _ = tadicMultisegment ρ (X.m + 1) 2 _
    refine sum_twist_eq_tadicMultisegment ρ _ 2 _ _ _ rfl ?_
    rw [ArtinBlock.seg_withSpecial_base, hΓ]
    change ρ.twist (0 - ((((X.m + 1 : ℕ) : ℝ) - 1) / 2)) = _
    congr 1
    push_cast
    ring
  exact ⟨ρ, X.m + 1, Nat.succ_pos _, hρ, h1, h2⟩

/-- A reversed list of even length consists entirely of dual pairs, even if
some of the classes are fixed by duality or occur with multiplicity. -/
private theorem pairs_of_reverse {α : Type*} {D : α → α} (hD : Function.Involutive D)
    {a : ℕ} (b : Fin (a+a) → α) (hb : ∀ i, b i.rev = D (b i)) :
    DualPairs.pairCount D (List.ofFn b : Multiset α) = a := by
  let f : Fin a → α := fun i => b (Fin.castAdd a i)
  let g : Fin a → α := fun i => b (Fin.natAdd a i)
  let P : Multiset α := Finset.univ.val.map f
  have hsplit : (List.ofFn b : Multiset α) = P + P.map D := by
    have hsum : List.ofFn b = List.ofFn f ++ List.ofFn g := List.ofFn_add
    rw [hsum, ← Multiset.coe_add, ← Fin.univ_val_map, ← Fin.univ_val_map]
    apply congrArg (P + ·)
    have hg : g = (D ∘ f) ∘ Fin.revPerm := by
      funext i
      change b (Fin.natAdd a i) = D (b (Fin.castAdd a i.rev))
      rw [← hb]
      congr 1
      apply Fin.ext
      simp only [Fin.val_natAdd, Fin.val_rev, Fin.val_castAdd]
      omega
    change Finset.univ.val.map g = (Finset.univ.val.map f).map D
    rw [hg, ← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_map]
  have h := DualPairs.pairCount_add hD (M := 0) (by simp) P
  have hz : DualPairs.pairCount D 0 = 0 := by simp [DualPairs.pairCount]
  rw [hsplit]
  simpa only [P, add_zero, hz, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin] using h

namespace RowContext
variable (r : RowContext.{u,t,l} F E) {a n k : ℕ} {d : Fin k → ℕ}
    {X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    {ρ : (fieldData F E).CuspidalDatum.{max u l,u}}
    {W : CuspidalWord.{u,l} (fieldData F E) n (a+a)}

private theorem reflected_norm (hρ : ρ.IsUnitary) (s : ℝ) :
    (ρ.twist (-s)).scalarUniformizerNorm = (ρ.twist s).scalarUniformizerNorm⁻¹ := by
  rw [CuspidalDatum.scalarUniformizerNorm_twist, CuspidalDatum.scalarUniformizerNorm_twist,
    SpehPair.scalarUniformizerNorm_eq_one_of_isUnitary hρ, one_mul, one_mul, mul_neg,
    Real.rpow_neg (by positivity)]

/-- Duality on the Weil classes is detected by the scalar norm on the real
line through a single unitary cuspidal class. -/
theorem word_pairs {ε : ℂ} (hp : ∀ i, r.Parity (X i) ε) (hd : ∀ i, 0 < d i)
    (hρ : ρ.IsUnitary)
    (hc : (List.ofFn W.label : Multiset _) = (∑ i, rowLabel r.cuspidalPart (X i)).cuspidalContent)
    (hw : ∀ i, ∃ s : ℝ, W.label i = ρ.twist s ∧ W.label i.rev = ρ.twist (-s)) :
    (∀ i j, (W.label i).rank = (W.label j).rank) ∧ W.Paired r.σ r.square ∧
      MixedCross.sign r.lift X = (-1 : ℂ) ^ a := by
  let P := ∑ i, infinitesimalClasses (aClassOf (X i))
  let L := r.weilColumns
  have he : P.map L.ρ = (List.ofFn W.label : Multiset _) :=
    (L.paired X hp hd).content.trans hc.symm
  have hmem : ∀ i, ∃ b ∈ P, L.ρ b = W.label i := by
    intro i
    apply Multiset.mem_map.mp
    rw [he]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  choose b hb heq using hmem
  have hlist : (List.ofFn b : Multiset _) = P := by
    apply Multiset.map_injective L.faithful
    rw [he, Multiset.map_coe, List.map_ofFn, show L.ρ ∘ b = W.label from funext heq]
  have hdual : ∀ i, b i.rev = r.weilDual (b i) := by
    intro i
    have hi : r.weilDual (b i) ∈ P := by
      have hstable : P.map r.weilDual = P := (L.paired X hp hd).stable
      rw [← hstable]
      exact Multiset.mem_map.mpr ⟨b i, hb i, rfl⟩
    have hi' : L.ρ (r.weilDual (b i)) ∈ (List.ofFn W.label : Multiset _) := by
      rw [← he]
      exact Multiset.mem_map.mpr ⟨_, hi, rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hi')
    obtain ⟨s,hs,hs'⟩ := hw i
    obtain ⟨t,ht,_⟩ := hw j
    have ht' : L.ρ (r.weilDual (b i)) = ρ.twist t := hj.symm.trans ht
    have hnorm := (L.matched (b i)).norm
    rw [ht', heq i, hs, ← reflected_norm hρ s] at hnorm
    have hts : t = -s := ρ.strictAnti_scalarUniformizerNorm_twist.injective hnorm
    apply L.faithful
    rw [heq, hs', ht', hts]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    obtain ⟨s,hs,_⟩ := hw i
    obtain ⟨t,ht,_⟩ := hw j
    rw [hs,ht]
    rfl
  · intro i
    change r.Matched (W.label i) (W.label i.rev)
    rw [← heq, ← heq, hdual]
    exact L.matched (b i)
  · change (-1 : ℂ) ^ DualPairs.pairCount r.weilDual P = _
    rw [← hlist, pairs_of_reverse r.weilDual_involutive b hdual]

end RowContext
end Langlands.Endoscopy.CoTempered.MixedOperators
