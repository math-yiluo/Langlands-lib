import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementSurjections
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairQuotientReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LabelledInducingData

/-! # The quotient obtained by restoring the highest exponent of a segment -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open private realizes_centered_segmentReversal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage
open private segmentReversal_nonnegativeInversions from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairImage
open private surjection_of_heq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairQuotientReduction

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev topFusionLengths (k : ℕ) : Fin 2 → ℕ := ![0, k]

/-- The two coarse blocks for the highest discrete-series entry and the remaining segment. -/
abbrev segmentTopFusionShape (n k : ℕ) :=
  segmentBlockShape (fun _ : Fin 2 => n) (topFusionLengths k)

variable {F : Type} [RCLike F]

/-- The singleton coefficient and the centered quotient of the remaining entries. -/
def segmentTopFusionBlocks {n k : ℕ} (δ : Block F (n + 1))
    (Jtail : Block F ((k + 1) * (n + 1))) : Blocks F (segmentTopFusionShape n k) :=
  Fin.cases (motive := fun i : Fin 2 => Block F ((segmentTopFusionShape n k).size i))
    (cast (congrArg (Block F) (Nat.one_mul (n + 1)).symm) δ)
    (Fin.cases (motive := fun i : Fin 1 => Block F ((segmentTopFusionShape n k).size i.succ))
      Jtail (fun i => i.elim0))

/-- The outer shifts that put the highest entry and the shortened segment
at their positions in the full centered segment. -/
def segmentTopFusionParameter (k : ℕ) : Fin 2 → ℂ :=
  ![(((k + 1 : ℕ) : ℝ) / 2 : ℝ), -(1 / 2 : ℂ)]

private theorem topFusionRank (n k : ℕ) :
    (k + 1 + 1) * (n + 1) = ∑ i : Fin 2, (topFusionLengths k i + 1) * (n + 1) := by
  rw [Fin.sum_univ_two]
  change (k + 1 + 1) * (n + 1) = 1 * (n + 1) + (k + 1) * (n + 1)
  rw [Nat.add_mul, Nat.add_comm]

/-- Inducing the highest entry and the shortened centered segment at their
shifts in the full segment surjects onto the full centered quotient. -/
def CenteredSegmentTopFusionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n k : ℕ) (δ : Block F (n + 1)) (Jtail : Block F ((k + 1) * (n + 1)))
    (J : Block F (∑ i : Fin 2, (topFusionLengths k i + 1) * (n + 1))),
    δ.IsIrreducibleAdmissible ∧ (∃ x : ℝ, IsDiscreteSeriesBlock S δ x) →
    IsSegmentQuotient Jtail δ k n.succ_pos rfl (-(k : ℝ) / 2) →
    IsSegmentQuotient J δ (k + 1) n.succ_pos (topFusionRank n k) (-((k + 1 : ℕ) : ℝ) / 2) →
    ∃ Q : HarishChandraPair.coefficientIntertwiners
      (inducedRep (segmentTopFusionBlocks δ Jtail) (segmentTopFusionParameter k))
      (inducedLie (segmentTopFusionBlocks δ Jtail) (segmentTopFusionParameter k)) J.gkRep J.gkLie,
      Function.Surjective Q.1

private theorem singletonFusionBlock_isSegmentQuotient {N d : ℕ} {δ : Block F d}
    (hδ : δ.IsIrreducibleAdmissible) (hd : 0 < d) (h : (0 + 1) * d = N) :
    IsSegmentQuotient (cast (congrArg (Block F) ((Nat.one_mul d).symm.trans h)) δ)
      δ 0 hd h (-(0 : ℝ) / 2) := by
  have hr : d = N := (Nat.one_mul d).symm.trans h
  cases hr
  simpa only [cast_eq, Nat.cast_zero] using isSegmentQuotient_self_zero δ hδ hd h

private theorem topFusionBlocks_isSegmentQuotient {n k : ℕ} {δ : Block F (n + 1)}
    {Jtail : Block F ((k + 1) * (n + 1))} (hδ : δ.IsIrreducibleAdmissible)
    (hJtail : IsSegmentQuotient Jtail δ k n.succ_pos rfl (-(k : ℝ) / 2)) (i : Fin 2) :
    IsSegmentQuotient (segmentTopFusionBlocks δ Jtail i) δ (topFusionLengths k i)
      n.succ_pos rfl (-((topFusionLengths k i : ℕ) : ℝ) / 2) := by
  fin_cases i
  · change IsSegmentQuotient (cast (congrArg (Block F) (Nat.one_mul (n + 1)).symm) δ)
      δ 0 n.succ_pos rfl (-((0 : ℕ) : ℝ) / 2)
    rw [Nat.cast_zero]
    exact singletonFusionBlock_isSegmentQuotient hδ n.succ_pos rfl
  · exact hJtail

variable [MeasurableSpace F] {S : ParameterSystem F}

private theorem topFusionInduction_nontrivial
    (hR : DiscreteSeriesSegmentRealizationFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hNV : DiscreteSeriesNormalizedNonvanishingFor F S)
    {n k : ℕ} {δ : Block F (n + 1)} {Jtail : Block F ((k + 1) * (n + 1))}
    (hδ : δ.IsIrreducibleAdmissible ∧ (∃ x : ℝ, IsDiscreteSeriesBlock S δ x))
    (hJtail : IsSegmentQuotient Jtail δ k n.succ_pos rfl (-(k : ℝ) / 2)) :
    Nontrivial (inducedKFinite (segmentTopFusionBlocks δ Jtail) (segmentTopFusionParameter k)) := by
  let l := topFusionLengths k
  let π := segmentBlocks (n := fun _ => n) l (fun _ => δ)
  let s := segmentParameter l (segmentTopFusionParameter k)
  let a : Fˣ := 1
  obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions hH a π (fun _ => hδ)
    (segmentReversal l) s (segmentReversal_nonnegativeInversions l (segmentTopFusionParameter k))
  obtain ⟨E, _, hED⟩ := realizes_centered_segmentReversal hR a (fun _ => n) l (fun _ => δ)
    (fun _ => hδ) (segmentTopFusionBlocks δ Jtail) (topFusionBlocks_isSegmentQuotient hδ.1 hJtail)
    (segmentTopFusionParameter k)
  by_contra hnz
  have hsub := not_nontrivial_iff_subsingleton.mp hnz
  have hzero : E.1 = 0 := LinearMap.ext fun f => by rw [hsub.elim f 0]; simp
  have hDzero : LinearMap.range D.1 = ⊥ := by rw [← hED D hD, hzero, LinearMap.range_zero]
  exact hNV a _ _ π (fun _ => hδ) (segmentReversal l) s D hD
    (Subtype.ext (LinearMap.range_eq_bot.mp hDzero))

private theorem flattenTopFusion_position {k : ℕ} (i : Fin 2)
    (j : Fin (topFusionLengths k i + 1)) :
    (segmentPosition (topFusionLengths k) ⟨i, j⟩).val = i.val + j.val := by
  fin_cases i <;> simp [segmentPosition, finSigmaFinEquiv_apply, topFusionLengths]

set_option maxHeartbeats 2400000 in
private theorem centeredSegmentTopFusionFor
    (hQ : RefinementToBlockSurjectionsFor F) (hL : LanglandsQuotientImageFor F S)
    (hR : DiscreteSeriesSegmentRealizationFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hNV : DiscreteSeriesNormalizedNonvanishingFor F S) : CenteredSegmentTopFusionFor F S := by
  intro n k δ Jtail J hδ hJtail hJ
  let l := topFusionLengths k
  let B := segmentTopFusionShape n k
  let R := segmentRefinement (fun _ => n) l
  let π (i : Fin 2) : Blocks F (R i) := fun _ => δ
  let v (i : Fin 2) (j : Fin (l i + 1)) :=
    ((-(l i : ℝ) / 2 + l i - j.val : ℝ) : ℂ)
  let Jpair := segmentTopFusionBlocks δ Jtail
  let s := segmentTopFusionParameter k
  have hinner (i : Fin 2) : ∃ q : HarishChandraPair.coefficientIntertwiners
      (inducedRep (π i) (v i)) (inducedLie (π i) (v i)) (Jpair i).gkRep (Jpair i).gkLie,
      Function.Surjective q.1 := by
    obtain ⟨q, hq, hsurj⟩ := (topFusionBlocks_isSegmentQuotient hδ.1 hJtail i).2
    exact ⟨⟨q, hq⟩, hsurj⟩
  have hQflat := hQ _ B R π v Jpair s (fun _ _ => hδ.1.2) hinner
  let C := repeatedShape (k + 1) (n + 1) n.succ_pos (topFusionRank n k)
  let ρ : Blocks F C := fun _ => δ
  let t (j : Fin C.length) := ((-((k + 1 : ℕ) : ℝ) / 2 + (k + 1 : ℕ) - j.val : ℝ) : ℂ)
  let e := B.flattenBlockEquiv R
  have hlen : (B.flatten R).length = C.length := by
    change (∑ i : Fin 2, (l i + 1)) = k + 1 + 1
    rw [Fin.sum_univ_two]
    change 1 + (k + 1) = k + 1 + 1
    omega
  let e' := e.trans (finCongr hlen)
  have halign := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (B := B) (S := R) π) (π' := ρ)
    (s := complexRefinedParameter B R v s) (s' := t)
    e e' (fun _ => rfl) (B.flatten_size_flattenBlockEquiv R) ?_ ?_
  · have hQstd : ∃ Q : InducedMap ρ t Jpair s, Function.Surjective Q.1 := by
      have hB := eq_of_heq halign.2.1
      exact surjection_of_heq hB halign.2.2.1 halign.2.2.2 hQflat
    obtain ⟨Q, hQs⟩ := hQstd
    have hnz := topFusionInduction_nontrivial hR hH hNV hδ hJtail
    obtain ⟨hJirr, q, hq, hqs⟩ := hJ
    have ht : Antitone (fun j => (t j).re) := by
      intro i j hij
      have h : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
      simp only [t, Complex.ofReal_re]
      linarith
    obtain ⟨⟨P, hP, hPreg⟩, hMax⟩ := hL 1 _ C ρ (fun _ => hδ) t ht
    obtain ⟨hker, hproper, hmax⟩ := hMax (P.value t) ⟨P, hP, hPreg, rfl⟩
    obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
    obtain ⟨hQK, hQL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp Q.2
    have hq0 : q ≠ 0 := by
      let _ : Nontrivial J.KFinite := hJirr.1.1
      obtain ⟨u, hu⟩ := exists_ne (0 : J.KFinite)
      obtain ⟨f, rfl⟩ := hqs u
      rintro rfl
      exact hu rfl
    have hQproper : LinearMap.ker Q.1 ≠ ⊤ := by
      obtain ⟨u, hu⟩ := exists_ne (0 : inducedKFinite Jpair s)
      obtain ⟨f, hf⟩ := hQs u
      intro htop
      rw [LinearMap.ker_eq_top.mp htop, LinearMap.zero_apply] at hf
      exact hu hf.symm
    have hle : LinearMap.ker Q.1 ≤ LinearMap.ker q :=
      (hmax _ (isGKSubmodule_ker_of_intertwine hQK hQL) hQproper).trans
        (eq_ker_of_largest_proper hqK hqL hJirr.1 hq0 hker hproper hmax).le
    let T := ((LinearMap.ker Q.1).liftQ q hle).comp (Q.1.quotKerEquivOfSurjective hQs).symm.toLinearMap
    have hT (f : inducedKFinite ρ t) : T (Q.1 f) = q f := by
      change (LinearMap.ker Q.1).liftQ q hle
        ((Q.1.quotKerEquivOfSurjective hQs).symm (Q.1 f)) = q f
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
      rfl
    refine ⟨⟨T, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · intro a u
      obtain ⟨f, rfl⟩ := hQs u
      rw [← hQK, hT, hT, hqK]
    · intro X u
      obtain ⟨f, rfl⟩ := hQs u
      rw [← hQL, hT, hT, hqL]
    · intro u
      obtain ⟨f, rfl⟩ := hqs u
      exact ⟨Q.1 f, hT f⟩
  · rintro ⟨i, j⟩
    change HEq (π (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2) δ
    exact HEq.rfl
  · rintro ⟨i, j⟩
    change s (e.symm (e ⟨i, j⟩)).1 + v (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 = t (e' ⟨i, j⟩)
    rw [Equiv.symm_apply_apply]
    have hpos : (e' ⟨i, j⟩).val = i.val + j.val := flattenTopFusion_position i j
    simp only [t, hpos, Nat.cast_add]
    fin_cases i <;> simp [s, segmentTopFusionParameter, v, l, topFusionLengths] <;> ring

/-- The highest-entry fusion surjection over both archimedean fields. -/
def CenteredSegmentTopFusionStatement : Prop :=
  CenteredSegmentTopFusionFor ℝ realParameterSystem ∧
    CenteredSegmentTopFusionFor ℂ complexParameterSystem

theorem centeredSegmentTopFusion : CenteredSegmentTopFusionStatement :=
  ⟨centeredSegmentTopFusionFor refinementSurjections.1.1 langlandsQuotientImage.1
      realDiscreteSeriesSegmentRealization realDiscreteInversionHolomorphy
      discreteSeriesNormalizedNonvanishing.1,
    centeredSegmentTopFusionFor refinementSurjections.2.1 langlandsQuotientImage.2
      complexDiscreteSeriesSegmentRealization discreteSeriesInversionHalfPlane.1
      discreteSeriesNormalizedNonvanishing.2⟩

end Langlands.NormalizedIntertwining.Archimedean
