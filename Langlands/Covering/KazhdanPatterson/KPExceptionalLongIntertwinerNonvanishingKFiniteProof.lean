import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerKFiniteAverage
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerKFiniteSmooth
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningExistenceProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwiningLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit

/-! # Nonvanishing of the exceptional long intertwiner on compact-finite sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 3200000 in
/-- The normalized exceptional long intertwiner is nonzero on the space of
archimedean compact-finite sections. -/
theorem kpExceptionalLongIntertwinerNonvanishingKFinite :
    KPExceptionalLongIntertwinerNonvanishingKFiniteStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  let exponent (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  change KPExceptionalLongIntertwinerNonvanishingKFiniteProperties D c hOpen hπ exponent σ hσ ε μ
  have hfact : KPFactorizableSectionsProperties D c hOpen hπ exponent σ hσ ε :=
    kpFactorizableSectionsStatement_holds.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  have hsvn : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε :=
    kpAdelicStoneVonNeumann.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  have hex : KPNormalizedIntertwiningExistenceProperties D c hOpen hπ exponent σ hσ ε :=
    kpNormalizedIntertwiningExistence.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  obtain ⟨N, hN⟩ := hex μ hμ
  intro ω l hEis hl hω χ hχ Λ hΛ Iw U hIw hmer Ĩ hĨ
  let P := kpNumberFieldAdelicProjection D
  let w := (Fin.revPerm : Equiv.Perm (Fin r))
  have hsmooth : ∃ f ∈ kpEisensteinSections D c σ hOpen hπ exponent hσ ω,
      N w (flatBorelFamily P f 0) ≠ 0 := by
    by_cases hr : 2 ≤ r
    · cases r with
      | zero => omega
      | succ m =>
        exact LongKFinite.smooth_succ hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε μ
          hr hε hμ hfact hsvn hN hEis hl hω hχ hΛ
    · let _ : Subsingleton (Fin r) := ⟨fun i j => Fin.ext (by omega)⟩
      have hcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
      exact LongKFinite.smooth_smallRank D c hOpen hπ σ hσ exponent μ hζ hcent hμ
        hfact hsvn hN hEis hl
  obtain ⟨v, hv, hnv⟩ := hsmooth
  have hroot := fun ω' hω' (i j : Fin r) (hj : i ≠ j) =>
    kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω' hω' hj
  have hcomm := fun (i j : Fin r) (hj : i ≠ j) =>
    kpWeil_commutatorElement_coroot_pow_eq_one hζ c hc ρ hJ s hs hcoeff hj
  let Ω := kpExceptionalIntertwiningChamber l
  have hΩo := isOpen_kpExceptionalIntertwiningChamber l
  have hla : StrictAnti l := by
    intro i j hij
    have hgap := hω.natCast_mul_sub_eq hl hij.le
    have hpos : 0 < (j.val : ℝ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
    exact sub_pos.mp (pos_of_mul_pos_right (hgap ▸ hpos) (Nat.cast_nonneg n))
  have h0Ω : (0 : Fin r → ℂ) ∈ Ω := by simpa [Ω, kpExceptionalIntertwiningChamber] using hla
  obtain ⟨f, hf, hnf⟩ := hN.exists_compactFinite_ne_zero hμ hroot hcomm hEis hl w
    (LongKFinite.chamber_subset n l h0Ω) hv hnv
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hnf
  obtain ⟨q, O, hq, hq0, ho, ⟨ν₀, hν₀⟩, hsub, heq⟩ := LongKFinite.comparison hN hEis hl hχ hΛ
    (isOpen_kpEisensteinConvergenceSet l)
    ((isOpen_kpEisensteinConvergenceSet_inter_regular l 0).2.mono Set.inter_subset_left) Set.Subset.rfl
  let E (ν : Fin r → ℂ) := q ν * kpNormalizedFlatSection D N w (flatBorelFamily P f) ν g
  have hE0 : E 0 ≠ 0 := by
    apply mul_ne_zero hq0
    have hw : kpWeylParameter w (0 : Fin r → ℂ) = 0 := rfl
    rw [kpNormalizedFlatSection, hw, neg_zero, flatBorelFamily_zero]
    exact hg
  obtain ⟨η, L, hη, hi, hL⟩ := exists_kpIntertwiningNormalizationFactors exponent (hroot ω hEis) hcomm
  have hE : DifferentiableOn ℂ E Ω := hq.differentiableOn.mul
    ((hN.differentiableOn_untwist hEis hl hη hi hL w hf.1 (isFlatBorelFamily_flatBorelFamily P f) g).mono
      (LongKFinite.chamber_subset n l))
  set Pos := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) with hPos
  have hmemPos : ∀ p ∈ Pos, p.1 < p.2 := fun p hp => (Finset.mem_filter.mp hp).2
  have hn : n ≠ 0 := NeZero.ne n
  have hmerΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  obtain ⟨hUo, hUd, -, -⟩ := isMeromorphicOn_iff.1 (hmer f hf g)
  -- The points at which the completed L-functions are analytic.
  set G₀ := {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    with hG₀
  set G₁ := {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}
    with hG₁
  have hG₀o : IsOpen G₀ := by
    have h := isOpen_setOf_forall_analyticAt_affine n 0 Λ
    simp only [zero_add] at h
    exact h
  have hG₀d : Dense G₀ := by
    have h := dense_setOf_forall_analyticAt_affine n 0 hmerΛ
    simp only [zero_add] at h
    exact h
  have hG₁o : IsOpen G₁ := isOpen_setOf_forall_analyticAt_affine n 1 Λ
  have hG₁d : Dense G₁ := dense_setOf_forall_analyticAt_affine n 1 hmerΛ
  -- Continue the identity for just the compact-finite section found above.
  let u₀ (p : Fin r × Fin r) (ν : Fin r → ℂ) := (n : ℂ) * (ν p.1 - ν p.2)
  let u₁ (p : Fin r × Fin r) (ν : Fin r → ℂ) := 1 + u₀ p ν
  have hd (x : Fin r → ℂ) : Dense {ν | ∀ p ∈ Pos, u₁ p ν ≠ u₁ p x ∧ u₀ p ν ≠ u₀ p x} := by
    simpa [u₁, u₀, Pos, Fin.rev_lt_rev] using
      NormalizedCoefficient.dense_inversions_root_ne n hn Fin.revPerm x
  have hm (p : Fin r × Fin r) (hp : p ∈ Pos) := hmerΛ _ _ (hmemPos p hp)
  have hid := NormalizedCoefficient.eq_of_eq_on_open (u := u₁) (u' := u₀)
    (fun p => by unfold u₁ u₀; fun_prop) (fun p => by unfold u₀; fun_prop) hd
    (L := fun p => Λ p.1 p.2) (L' := fun p => Λ p.1 p.2) hm hm hΩo
    (convex_kpExceptionalIntertwiningChamber l) ho
    ⟨ν₀, hν₀, kpEisensteinConvergenceSet_subset_kpExceptionalIntertwiningChamber l (hsub hν₀)⟩
    (hmer f hf g) hE (by
      intro ν hν _ _
      obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (P g)
      have h1 := hIw ν (hsub hν.1) f hf _ (isFlatBorelFamily_flatBorelFamily P f) g t ht
      have h2 := borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ exponent σ hσ μ
        Fin.revPerm (flatBorelFamily P f ν) ν ht
      have hrev : (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹ i)) = fun i => ν (Fin.rev i) := by
        funext i
        simp [Equiv.Perm.inv_def, Fin.revPerm_symm]
      rw [hrev, h1] at h2
      have h3 := mul_left_cancel₀ (borelHeightCharacter_ne_zero _ _) h2
      change _ * Iw ν f g = _
      rw [h3]
      exact heq ν hν.1 f hf.1 g)
  -- Take the limit at zero.
  obtain ⟨a, ha, hlimA⟩ :=
    kpWeil_tendsto_normalizingProduct hζ c hc ρ hJ s hs hcoeff ω hω χ hχ Λ hΛ
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  set Dom := {ν : Fin r → ℂ | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    with hDom
  have hDomo : IsOpen Dom := hUo.inter hG₀o
  have hDomd : Dense Dom := hUd.inter_of_isOpen_left hG₀d hUo
  have hlimA' := hlimA.mono_left (nhdsWithin_mono (0 : Fin r → ℂ)
    (Set.inter_subset_right : Dom ∩ G₁ ⊆ G₁))
  have hB : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ p ∈ Pos,
      AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) → Λ p.1 p.2 (n * (ν p.1 - ν p.2)) ≠ 0 := by
    refine (eventually_all_finset Pos).mpr fun p hp => ?_
    have hp' := hmemPos p hp
    obtain ⟨g₀, hg₀, hg₀Λ⟩ :=
      hω.exists_analyticAt_inv_completedLFunction hl hp' (hχ _ _ hp') (hΛ _ _ hp')
    have hz : Tendsto (fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) (𝓝 0) (𝓝 0) := by
      have hzc : Continuous (fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) := by fun_prop
      simpa using hzc.tendsto 0
    exact hz.eventually (eventually_ne_zero_of_eq_inv ((hmerΛ _ _ hp') 0 (Set.mem_univ 0))
      ((hΛ _ _ hp').not_eventually_eq_zero 0) hg₀.continuousAt hg₀Λ)
  have hlim : Tendsto (fun ν : Fin r → ℂ =>
      (∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Iw ν f g)
      (𝓝[Dom ∩ G₁] 0) (𝓝 ((a : ℂ)⁻¹ * E 0)) := by
    have hEc : Tendsto E (𝓝[Dom ∩ G₁] 0) (𝓝 (E 0)) :=
      (hE.continuousOn.continuousAt (hΩo.mem_nhds h0Ω)).tendsto.mono_left nhdsWithin_le_nhds
    refine ((hlimA'.inv₀ ha0).mul hEc).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hΩo.mem_nhds h0Ω),
      nhdsWithin_le_nhds hB, hlimA'.eventually_ne ha0] with ν hν hνΩ hνB hνA
    have hBne : ∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => hνB p hp (hν.1.2 _ _ (hmemPos p hp))
    have h := hid ν hνΩ hν.1.1 fun p hp =>
      ⟨hν.2 _ _ (hmemPos p hp), hν.1.2 _ _ (hmemPos p hp)⟩
    dsimp only [u₀, u₁] at h
    calc (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹ * E ν
        = (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹ *
            ((∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ *
              ((∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * E ν)) := by
          rw [inv_mul_cancel_left₀ hBne]
      _ = (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹ *
            ((∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ *
              ((∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * Iw ν f g)) := by
          rw [h]
      _ = (∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Iw ν f g := by
          rw [mul_left_comm _ (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))),
            inv_mul_cancel_left₀ hνA]
  -- Identify the limit with the residue.
  have : (𝓝[Dom ∩ G₁] (0 : Fin r → ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hDomd.inter_of_isOpen_left hG₁d hDomo 0)
  have hĨg : Ĩ f g = (a : ℂ)⁻¹ * E 0 :=
    tendsto_nhds_unique ((hĨ f hf g).mono_left (nhdsWithin_mono _ Set.inter_subset_left)) hlim
  refine ⟨f, hf, fun hĨf => ?_⟩
  have h0 : Ĩ f g = 0 := by rw [hĨf]; rfl
  rw [hĨg] at h0
  exact mul_ne_zero (inv_ne_zero ha0) hE0 h0

end Langlands.KazhdanPatterson
