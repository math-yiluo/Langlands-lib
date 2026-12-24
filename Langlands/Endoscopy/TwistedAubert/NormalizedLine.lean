import Langlands.Endoscopy.TwistedAubert.NormalizedReturn

/-! # Specialization along lines separating the inverted pairs -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CompactVariation
open GeneralLinear NormalizedIntertwining HarmonicAnalysis Filter _root_.Topology
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n}

/-- Unit separation is only required across inversions. Other coordinates may coincide. -/
def Separates {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℂ) : Prop :=
  ∀ ij ∈ permutationInversions m σ, 1 ≤ (d ij.1 - d ij.2).re

theorem Separates.inverse {σ : Equiv.Perm (Fin B.length)} {d : Fin B.length → ℂ}
    (hd : Separates σ d) : Separates σ⁻¹ (-(permutedParameter σ d)) := by
  intro ij hij
  obtain ⟨hlt,hinv⟩ := (mem_permutationInversions_iff _ _ _).mp hij
  have he : (σ⁻¹ ij.2,σ⁻¹ ij.1) ∈ permutationInversions B.length σ := by
    apply (mem_permutationInversions_iff _ _ _).mpr
    refine ⟨hinv,?_⟩
    simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] using hlt
  change 1 ≤ (- d (σ⁻¹ ij.1) - - d (σ⁻¹ ij.2)).re
  rw [neg_sub_neg]
  exact hd _ he

theorem regular_line {π : Blocks.{u,v} T B} {τ : Blocks.{u,v} T C}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {η : (κ → ℂ) → Fin C.length → ℂ} (P : RationalFamily π τ θ η)
    (d : κ → ℂ) (h : ∃ z : ℂ, P.IsRegularAt (z • d)) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, P.IsRegularAt (z • d) := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => P.denAt (z • d)) Set.univ := by
    intro z _
    have hl : AnalyticAt ℂ (fun w : ℂ => w • d) z := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp (f := fun w : ℂ => w • d)
      (analyticOnNhd_regularEval T P.den (z • d) (Set.mem_univ _)) hl
  obtain ⟨s,hs⟩ := h
  rcases (ha 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · exact False.elim (hs (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ _) hz (Set.mem_univ s)))
  · exact hn

variable {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {σ : Equiv.Perm (Fin B.length)} {d : Fin B.length → ℂ}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)

include hπ in
set_option maxHeartbeats 1100000 in
theorem regular_some_multiple (hd : Separates σ d) :
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation F ψ ν σ π P ∧ ∃ z : ℂ, P.IsRegularAt (z • d) := by
  obtain ⟨L,e,hL⟩ := inversionPairFactorsExistence.{u,v} p F ψ ν n B π hπ σ
  obtain ⟨U,hU⟩ := unnormalizedPresentationExistence_proof.{u,v} p F ψ ν n B π hπ σ
  have hb := exists_normalizingNumerator_mul_denAt_ne_zero hL hU
  refine ⟨normalizedScale L e U hb,isNormalizedPresentation_normalizedScale hL hU hb,?_⟩
  obtain ⟨c,hc⟩ := hU
  have hev : ∀ᶠ M : ℝ in atTop, (0 < M ∧ c < M) ∧
      ∀ ij ∈ permutationInversions B.length σ, ∀ x : ℂ, M < x.re →
        (L ij.1 ij.2).eval
          (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality x) ≠ 0 := by
    refine ((eventually_gt_atTop 0).and (eventually_gt_atTop c)).and ?_
    refine (eventually_all_finset _).mpr fun ij hij => ?_
    obtain ⟨a,ha⟩ := eval_spectralPoint_ne_zero_of_coeff_zero
      F.canonicalTopologicalData.residueCardinality_gt_one
      (isBlockPairLPolynomial_coeff_zero (hL ij hij).1)
    filter_upwards [eventually_ge_atTop a] with M hM x hx using ha x (lt_of_le_of_lt hM hx)
  obtain ⟨M,⟨hpos,hcM⟩,hM⟩ := hev.exists
  let t := (M : ℂ) • d
  have hre : ∀ ij ∈ permutationInversions B.length σ, M ≤ (t ij.1 - t ij.2).re := by
    intro ij hij
    change M ≤ ((M : ℂ) * d ij.1 - (M : ℂ) * d ij.2).re
    rw [← mul_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact le_mul_of_one_le_right hpos.le (hd ij hij)
  refine ⟨(M : ℂ),?_⟩
  rw [RationalFamily.IsRegularAt,normalizedScale_denAt]
  refine mul_ne_zero ?_ (hc t (fun ij hij => hcM.trans_le (hre ij hij))).1
  rw [normalizingNumerator]
  refine Finset.prod_ne_zero_iff.mpr fun ij hij => hM ij hij _ ?_
  have h := hre ij hij
  simp only [t,Complex.sub_re,Complex.add_re,Complex.one_re] at h ⊢
  linarith

include hπ in
set_option maxHeartbeats 1500000 in
theorem inverse_line (hd : Separates σ d) :
    ∃ (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
      (R : RationalFamily (permutedBlocks σ π) π (permutedParameter σ) id),
      IsNormalizedPresentation F ψ ν σ π P ∧ InverseAlong P R (fun z => z • d) := by
  obtain ⟨P,hP,hp⟩ := regular_some_multiple ψ ν hπ hd
  obtain ⟨Q,hQ,hq⟩ := regular_some_multiple (B := permutedShape B σ) (π := permutedBlocks σ π)
    ψ ν (fun i => hπ (σ⁻¹ i)) (hd.inverse (B := B))
  have hqr : ∃ z : ℂ, (backward Q).IsRegularAt (z • d) := by
    obtain ⟨z,hz⟩ := hq
    refine ⟨-z,?_⟩
    apply ne_of_eq_of_ne (backward_denAt Q (-z • d))
    rw [neg_smul]
    rw [smul_neg] at hz
    exact hz
  refine ⟨P,backward Q,hP,?_⟩
  filter_upwards [regular_line P d hp,regular_line (backward Q) d hqr] with z hz ht
  refine ⟨hz,ht,backward_inverse hπ hP hQ hz ?_⟩
  exact ne_of_eq_of_ne (backward_denAt Q (z • d)).symm ht

/-- Act on the two inducing models at zero using the identifications
on the maximal compact subgroup. -/
def fixedMap {ρ : Blocks.{u,v} T B} {τ : Blocks.{u,v} T C}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ} (A : InducedMap T B ρ s τ t) :
    induced T B ρ 0 →ₗ[ℂ] induced T C τ 0 :=
  (extendParameterEquiv τ t 0).toLinearMap.comp
    (A.toLinearMap.comp (extendParameterEquiv ρ 0 s).toLinearMap)

include hπ in
set_option maxHeartbeats 1400000 in
theorem normalized_common (hd : Separates σ d)
    {a : ℂ → Module.End ℂ (induced F.canonicalTopologicalData B π 0)}
    {b : ℂ → Module.End ℂ (induced F.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) 0)}
    (ha : AnalyticOperator a) (hb : AnalyticOperator b)
    (h : ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ A, IsNormalizedValue F ψ ν σ π (z • d) A →
      ∀ x, fixedMap A (a z x) = b z (fixedMap A x)) :
    letI := F.canonicalTopologicalData.topology
    CommonFactors (Rep.of (induced F.canonicalTopologicalData B π 0).representation) (a 0)
      (Rep.of (induced F.canonicalTopologicalData (permutedShape B σ)
        (permutedBlocks σ π) 0).representation) (b 0) := by
  obtain ⟨P,R,hP,he⟩ := inverse_line ψ ν hπ hd
  have hl : AnalyticAt ℂ (fun z : ℂ => z • d) 0 := analyticAt_id.smul analyticAt_const
  have hl' : AnalyticAt ℂ (fun z : ℂ => z • permutedParameter σ d) 0 :=
    analyticAt_id.smul analyticAt_const
  refine common P R hl he hl hl' (zero_smul ℂ d) (zero_smul ℂ (permutedParameter σ d))
    ha hb ?_
  filter_upwards [he,h] with z hz hA
  exact hA _ ⟨P,hP,hz.1,rfl⟩

end Langlands.Endoscopy.TwistedAubert.CompactVariation
