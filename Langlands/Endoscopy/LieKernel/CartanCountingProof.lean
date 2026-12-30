import Langlands.Endoscopy.LieKernel.CartanCounting
import Langlands.Endoscopy.LieKernel.CartanWeightCut
import Langlands.Endoscopy.LieKernel.CartanPacking

/-! # Counting contributing double cosets by torus mass -/

open MeasureTheory
open scoped Pointwise
namespace Langlands.Endoscopy.LieKernel.CartanTruncation

universe u v w

theorem counting : CartanCountingStatement.{u,v,w} := by
  classical
  intro Γ _ _ _ _ _ _ T ht dt _ h h1 hi hm hct hc ho hg K hk hko
    L _ a ha hsep ι _ wt b R W hR hW X hX
  let J := K.subgroupOf T
  have hJ : IsCompact (J : Set T) := ht.isClosedEmbedding_subtypeVal.isCompact_preimage hk
  have hJo : IsOpen (J : Set T) := hko.preimage continuous_subtype_val
  let vol := dt.real (J : Set T)
  have hv : 0 < vol := ENNReal.toReal_pos
    (hJo.measure_pos dt ⟨1, J.one_mem⟩).ne' hJ.measure_lt_top.ne
  obtain ⟨A, d, _, hshift⟩ := weight_cut wt b
  obtain ⟨B, hB⟩ := enlarge hko hW (hk.mul hW)
  obtain ⟨E, hE⟩ := enlarge hko hR hR
  let Z : ℝ := E * (A * (B * (2 / vol)))
  refine ⟨Z + 1, d, by unfold Z; positivity, fun n C hC ε hε => ?_⟩
  obtain ⟨Δ, hΔ, hδ⟩ := hshift n
  let P := R * (a '' (Δ : Set L)) * W
  let Q := W * R
  have hP : IsCompact P := (hR.mul (Δ.finite_toSet.image a).isCompact).mul hW
  have hQ : IsCompact Q := hW.mul hR
  obtain ⟨D, U, V, m, hD, hDo, hU, hV, hm', hvm, huv, hcut⟩ :=
    cutoff T dt h h1 hi hm hct hc ho ht hg (hC.union (hk.union (hP.union hQ))) hε
  obtain ⟨s, hcard, hpack⟩ := pack dt hJo hJ hU hV
    (fun t htt j hj => huv t htt j (Or.inr (Or.inl hj)))
  have hs : (s.card : ℝ) ≤ 2 / vol * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv]
    exact hcard.trans hvm
  obtain ⟨f, hf, hf'⟩ := hB (s.image Subtype.val)
  obtain ⟨Y, hY, hY'⟩ := extract a K hsep f
  have hYc : Y.card ≤ B * s.card :=
    hY.trans (hf.trans (Nat.mul_le_mul_left _ Finset.card_image_le))
  let S := (Δ ×ˢ Y).image fun p => a (p.1 + p.2)
  obtain ⟨F, hF, hF'⟩ := hE S
  refine ⟨D, m, F, hD, hDo, hm', fun p hp q hq => (hcut p (Or.inl hp) q (Or.inl hq)).1,
    ?_, ?_⟩
  · have hnat : F.card ≤ E * (A * (n + 1) ^ d * (B * s.card)) := by
      refine hF.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans ?_))
      rw [Finset.card_product]
      exact Nat.mul_le_mul hΔ hYc
    have hr : (F.card : ℝ) ≤ E * (A * ((n : ℝ) + 1) ^ d * (B * (s.card : ℝ))) := by
      exact_mod_cast hnat
    calc
      _ ≤ (E : ℝ) * (A * ((n : ℝ) + 1) ^ d * (B * (2 / vol * m))) := by
        refine hr.trans ?_
        gcongr
      _ = Z * ((n : ℝ) + 1) ^ d * m := by unfold Z; ring
      _ ≤ _ := by gcongr; linarith
  · intro g hgd hgx
    obtain ⟨u, hu, v, hv', y, hy, hz⟩ := hX n g hgx
    obtain ⟨δ, hδ', hsm⟩ := hδ y
    obtain ⟨p, hp, q, hq, t, ht'⟩ := hz (y - δ) hsm
    have hp' : u * a δ * p ∈ P :=
      Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_image_of_mem _ hδ')) hp
    have hq' : q * v ∈ Q := Set.mul_mem_mul hq hv'
    have hy' : a y = a δ * a (y - δ) := by rw [← ha, add_sub_cancel]
    have htt : t ∈ U := by
      apply (hcut _ (Or.inr (Or.inr (Or.inl hp'))) _ (Or.inr (Or.inr (Or.inr hq')))).2
      change u * a δ * p * t.val * (q * v) ∈ D
      simpa only [hy, hy', ht', mul_assoc] using hgd
    obtain ⟨r, hr, hr'⟩ := hpack t htt
    have hj : r.val⁻¹ * t.val ∈ K := hr'
    obtain ⟨g', hg', hmem⟩ := hf' p hp _ (Set.mul_mem_mul hj hq) r.val
      (Finset.mem_image_of_mem _ hr)
    have hm' : a (y - δ) ∈ DoubleCoset.doubleCoset g' K K := by
      rw [ht']
      convert hmem using 1
      group
    have hyy := hY' (y - δ) g' hg' hm'
    rw [hy]
    apply hF' u hu v hv'
    exact Finset.mem_image.mpr ⟨(δ, y - δ), Finset.mem_product.mpr ⟨hδ', hyy⟩,
      by simp⟩

end Langlands.Endoscopy.LieKernel.CartanTruncation
