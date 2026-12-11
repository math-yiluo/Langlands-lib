import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopFusion

/-! # Fusion of the lowest entry into a centered segment -/

open scoped BigOperators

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
open private singletonFusionBlock_isSegmentQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopFusion

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev bottomFusionLengths (k : ℕ) : Fin 2 → ℕ := ![k, 0]

/-- The two coarse blocks for the centered head and the lowest discrete-series entry. -/
abbrev segmentBottomFusionShape (n k : ℕ) :=
  segmentBlockShape (fun _ : Fin 2 => n) (bottomFusionLengths k)

variable {F : Type} [RCLike F]

/-- The centered quotient of the upper entries followed by the bottom singleton. -/
def segmentBottomFusionBlocks {n k : ℕ} (Jhead : Block F ((k + 1) * (n + 1)))
    (δ : Block F (n + 1)) : Blocks F (segmentBottomFusionShape n k) :=
  Fin.cases (motive := fun i : Fin 2 => Block F ((segmentBottomFusionShape n k).size i))
    Jhead
    (Fin.cases (motive := fun i : Fin 1 => Block F ((segmentBottomFusionShape n k).size i.succ))
      (cast (congrArg (Block F) (Nat.one_mul (n + 1)).symm) δ)
      (fun i => i.elim0))

/-- The shifts of the centered head and the lowest entry in the full centered segment. -/
def segmentBottomFusionParameter (k : ℕ) : Fin 2 → ℂ :=
  ![(1 / 2 : ℂ), (-(((k + 1 : ℕ) : ℝ) / 2) : ℝ)]

private theorem bottomFusionRank (n k : ℕ) :
    (k + 1 + 1) * (n + 1) = ∑ i : Fin 2, (bottomFusionLengths k i + 1) * (n + 1) := by
  rw [Fin.sum_univ_two]
  exact Nat.add_mul (k + 1) 1 (n + 1)

/-- Inducing the centered head and the lowest entry at their shifts in the
full segment surjects onto the full centered quotient. -/
def CenteredSegmentBottomFusionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n k : ℕ) (δ : Block F (n + 1)) (Jhead : Block F ((k + 1) * (n + 1)))
    (J : Block F (∑ i : Fin 2, (bottomFusionLengths k i + 1) * (n + 1))),
    δ.IsIrreducibleAdmissible ∧ (∃ x : ℝ, IsDiscreteSeriesBlock S δ x) →
    IsSegmentQuotient Jhead δ k n.succ_pos rfl (-(k : ℝ) / 2) →
    IsSegmentQuotient J δ (k + 1) n.succ_pos (bottomFusionRank n k) (-((k + 1 : ℕ) : ℝ) / 2) →
    ∃ Q : HarishChandraPair.coefficientIntertwiners
      (inducedRep (segmentBottomFusionBlocks Jhead δ) (segmentBottomFusionParameter k))
      (inducedLie (segmentBottomFusionBlocks Jhead δ) (segmentBottomFusionParameter k)) J.gkRep J.gkLie,
      Function.Surjective Q.1

private theorem bottomFusionBlocks_isSegmentQuotient {n k : ℕ} {δ : Block F (n + 1)}
    {Jhead : Block F ((k + 1) * (n + 1))} (hδ : δ.IsIrreducibleAdmissible)
    (hJhead : IsSegmentQuotient Jhead δ k n.succ_pos rfl (-(k : ℝ) / 2)) (i : Fin 2) :
    IsSegmentQuotient (segmentBottomFusionBlocks Jhead δ i) δ (bottomFusionLengths k i)
      n.succ_pos rfl (-((bottomFusionLengths k i : ℕ) : ℝ) / 2) := by
  fin_cases i
  · exact hJhead
  · change IsSegmentQuotient (cast (congrArg (Block F) (Nat.one_mul (n + 1)).symm) δ)
      δ 0 n.succ_pos rfl (-((0 : ℕ) : ℝ) / 2)
    rw [Nat.cast_zero]
    exact singletonFusionBlock_isSegmentQuotient hδ n.succ_pos rfl

variable [MeasurableSpace F] {S : ParameterSystem F}

private theorem bottomFusionInduction_nontrivial
    (hR : DiscreteSeriesSegmentRealizationFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hNV : DiscreteSeriesNormalizedNonvanishingFor F S)
    {n k : ℕ} {δ : Block F (n + 1)} {Jhead : Block F ((k + 1) * (n + 1))}
    (hδ : δ.IsIrreducibleAdmissible ∧ (∃ x : ℝ, IsDiscreteSeriesBlock S δ x))
    (hJhead : IsSegmentQuotient Jhead δ k n.succ_pos rfl (-(k : ℝ) / 2)) :
    Nontrivial (inducedKFinite (segmentBottomFusionBlocks Jhead δ) (segmentBottomFusionParameter k)) := by
  let l := bottomFusionLengths k
  let π := segmentBlocks (n := fun _ => n) l (fun _ => δ)
  let s := segmentParameter l (segmentBottomFusionParameter k)
  obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions hH 1 π (fun _ => hδ)
    (segmentReversal l) s (segmentReversal_nonnegativeInversions l (segmentBottomFusionParameter k))
  obtain ⟨E, _, hED⟩ := realizes_centered_segmentReversal hR 1 (fun _ => n) l (fun _ => δ)
    (fun _ => hδ) (segmentBottomFusionBlocks Jhead δ) (bottomFusionBlocks_isSegmentQuotient hδ.1 hJhead)
    (segmentBottomFusionParameter k)
  by_contra hnz
  have hsub := not_nontrivial_iff_subsingleton.mp hnz
  have hzero : E.1 = 0 := LinearMap.ext fun f => by rw [hsub.elim f 0]; simp
  have hDzero : LinearMap.range D.1 = ⊥ := by rw [← hED D hD, hzero, LinearMap.range_zero]
  exact hNV 1 _ _ π (fun _ => hδ) (segmentReversal l) s D hD
    (Subtype.ext (LinearMap.range_eq_bot.mp hDzero))

private theorem bottomFusionPosition {k : ℕ} (i : Fin 2)
    (j : Fin (bottomFusionLengths k i + 1)) :
    (segmentPosition (bottomFusionLengths k) ⟨i, j⟩).val =
      (if i = 0 then 0 else k + 1) + j.val := by
  fin_cases i <;> simp [segmentPosition, finSigmaFinEquiv_apply, bottomFusionLengths]

set_option maxHeartbeats 3200000 in
private theorem centeredSegmentBottomFusionFor
    (hQ : RefinementToBlockSurjectionsFor F) (hL : LanglandsQuotientImageFor F S)
    (hR : DiscreteSeriesSegmentRealizationFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hNV : DiscreteSeriesNormalizedNonvanishingFor F S) : CenteredSegmentBottomFusionFor F S := by
  intro n k δ Jhead J hδ hJhead hJ
  let l := bottomFusionLengths k
  let B := segmentBottomFusionShape n k
  let R := segmentRefinement (fun _ => n) l
  let π (i : Fin 2) : Blocks F (R i) := fun _ => δ
  let v (i : Fin 2) (j : Fin (l i + 1)) :=
    ((-(l i : ℝ) / 2 + l i - j.val : ℝ) : ℂ)
  let Jpair := segmentBottomFusionBlocks Jhead δ
  let s := segmentBottomFusionParameter k
  have hinner (i : Fin 2) : ∃ q : HarishChandraPair.coefficientIntertwiners
      (inducedRep (π i) (v i)) (inducedLie (π i) (v i)) (Jpair i).gkRep (Jpair i).gkLie,
      Function.Surjective q.1 := by
    obtain ⟨q, hq, hsurj⟩ := (bottomFusionBlocks_isSegmentQuotient hδ.1 hJhead i).2
    exact ⟨⟨q, hq⟩, hsurj⟩
  have hQflat := hQ _ B R π v Jpair s (fun _ _ => hδ.1.2) hinner
  let C := repeatedShape (k + 1) (n + 1) n.succ_pos (bottomFusionRank n k)
  let ρ : Blocks F C := fun _ => δ
  let t (j : Fin C.length) := ((-((k + 1 : ℕ) : ℝ) / 2 + (k + 1 : ℕ) - j.val : ℝ) : ℂ)
  let e := B.flattenBlockEquiv R
  have hlen : (B.flatten R).length = C.length := by
    change (∑ i : Fin 2, (l i + 1)) = k + 1 + 1
    rw [Fin.sum_univ_two]
    rfl
  let e' := e.trans (finCongr hlen)
  have halign := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (B := B) (S := R) π) (π' := ρ)
    (s := complexRefinedParameter B R v s) (s' := t)
    e e' (fun _ => rfl) (B.flatten_size_flattenBlockEquiv R) ?_ ?_
  · have hQstd : ∃ Q : InducedMap ρ t Jpair s, Function.Surjective Q.1 :=
      surjection_of_heq (eq_of_heq halign.2.1) halign.2.2.1 halign.2.2.2 hQflat
    obtain ⟨Q, hQs⟩ := hQstd
    have hnz := bottomFusionInduction_nontrivial hR hH hNV hδ hJhead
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
    have hpos : (e' ⟨i, j⟩).val = (if i = (0 : Fin 2) then 0 else k + 1) + j.val :=
      bottomFusionPosition i j
    simp only [t, hpos, Nat.cast_add]
    fin_cases i <;> simp [s, segmentBottomFusionParameter, v, l, bottomFusionLengths] <;> ring

/-- The lowest-entry fusion surjection over both archimedean fields. -/
def CenteredSegmentBottomFusionStatement : Prop :=
  CenteredSegmentBottomFusionFor ℝ realParameterSystem ∧
    CenteredSegmentBottomFusionFor ℂ complexParameterSystem

theorem centeredSegmentBottomFusion : CenteredSegmentBottomFusionStatement :=
  ⟨centeredSegmentBottomFusionFor refinementSurjections.1.1 langlandsQuotientImage.1
      realDiscreteSeriesSegmentRealization realDiscreteInversionHolomorphy
      discreteSeriesNormalizedNonvanishing.1,
    centeredSegmentBottomFusionFor refinementSurjections.2.1 langlandsQuotientImage.2
      complexDiscreteSeriesSegmentRealization discreteSeriesInversionHalfPlane.1
      discreteSeriesNormalizedNonvanishing.2⟩

end Langlands.NormalizedIntertwining.Archimedean
