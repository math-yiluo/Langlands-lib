import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.ParabolicLeviTrace
import Langlands.Representation.RealReductive.PositiveCartanChamber

/-! # The trace maximum on a compact orbit of a split vector -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.LinearLieGroup
open scoped Topology

namespace Langlands.RealReductive.ParabolicPair

open private adjoint_mem_pSpace trace_max_conditions from
  Langlands.Representation.RealReductive.PositiveCartanChamber
open private ambientAdjoint ad_commutator from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem mem_leviLie_of_commute_openChamber {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {Y : 𝔸} (hY : Y ∈ R.lieAlgebra)
    (hcomm : (H : 𝔸) * Y = Y * H) : Y ∈ P.leviLie := by
  rw [← P.rootSpace_zero_eq_leviLie, P.zeroRootSpace_eq_lieAdEigenspace_of_openChamber hH]
  exact ⟨hY, Module.End.mem_eigenspace_iff.mpr (by rw [adOp_apply, hcomm, sub_self, zero_smul])⟩

private theorem ad_mem_parabolic_of_chamber (hP : P.IsMinimal)
    {H T : P.splitPart} (hH : ∀ α ∈ P.positiveRoots, 0 < α H)
    (hT : ∀ α ∈ P.positiveRoots, 0 ≤ α T)
    (k : R.maximalCompact) (hk : R.ad (k : G) H = T) :
    (k : G) ∈ P.parabolicSubgroup := by
  have hback : R.ad (k : G)⁻¹ T = H := by
    apply (ambientAdjoint R (k : G)).injective
    change R.ad (k : G) (R.ad (k : G)⁻¹ T) = R.ad (k : G) H
    rw [R.ad_ad_inv, hk]
  have hsplit (X : 𝔸) (hX : X ∈ P.splitPart) : R.ad (k : G)⁻¹ X ∈ P.splitPart := by
    have hc := congrArg (R.ad (k : G)⁻¹) (P.commute _ T.property _ hX)
    rw [R.ad_map_mul, R.ad_map_mul, hback] at hc
    have hL := P.mem_leviLie_of_commute_openChamber hH
      (R.ad_mem_lieAlgebra_of_mem _ (P.splitPart_le hX)) hc
    refine hP _ (P.mem_leviLie.mp hL).1 ?_ (fun Y hY => ((P.mem_leviLie.mp hL).2 Y hY).eq.symm)
    rw [← R.ad_dagger_of_mem_maximalCompact (R.maximalCompact.inv_mem k.property), P.dagger_eq X hX]
  have hlevi : P.leviLie.map (R.ad (k : G)) ≤ P.leviLie := by
    rintro _ ⟨Y, hY, rfl⟩
    refine P.mem_leviLie.mpr ⟨R.ad_mem_lieAlgebra_of_mem _ (P.mem_leviLie.mp hY).1, fun X hX => ?_⟩
    have hc := congrArg (R.ad (k : G)) ((P.mem_leviLie.mp hY).2 _ (hsplit X hX)).eq
    rw [R.ad_map_mul, R.ad_map_mul, R.ad_ad_inv] at hc
    exact hc
  have hpos : (⨆ (μ : ℝ) (_ : 0 < μ), R.lieAlgebra.toSubmodule ⊓ (adOp (T : 𝔸)).eigenspace μ)
      ≤ P.nilradical := by
    rw [P.iSup_positiveLieAdEigenspace_eq]
    refine iSup₂_le fun α hα => ?_
    by_cases hbot : P.rootSpace α = ⊥
    · rw [hbot]
      exact bot_le
    have hα₀ : α ≠ 0 := by
      rintro rfl
      simp only [LinearMap.zero_apply, lt_self_iff_false] at hα
    have hroot : P.IsRoot α := ⟨hα₀, hbot⟩
    obtain hneg | hp := lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hroot)
    · have h := hT (-α) ⟨P.isRoot_neg hroot, neg_pos.mpr hneg⟩
      rw [LinearMap.neg_apply, neg_nonneg] at h
      exact (not_lt_of_ge h hα).elim
    · exact le_iSup₂ (f := fun β (_ : β ∈ P.positiveRoots) => P.rootSpace β) α ⟨hroot, hp⟩
  have hnil : P.nilradical.map (R.ad (k : G)) ≤ P.nilradical := by
    conv_lhs => rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH, Submodule.map_iSup]
    simp only [Submodule.map_iSup]
    refine iSup₂_le fun μ hμ _ hY => hpos ?_
    obtain ⟨Y, ⟨hY, he⟩, rfl⟩ := hY
    refine (le_iSup₂ (f := fun μ (_ : 0 < μ) =>
      R.lieAlgebra.toSubmodule ⊓ (adOp (T : 𝔸)).eigenspace μ) μ hμ)
        ⟨R.ad_mem_lieAlgebra_of_mem _ hY, Module.End.mem_eigenspace_iff.mpr ?_⟩
    have he' := congrArg (R.ad (k : G)) (Module.End.mem_eigenspace_iff.mp he)
    rw [adOp_apply, ad_commutator, hk, map_smul] at he'
    exact he'
  apply P.mem_parabolicSubgroup.mpr
  apply Submodule.eq_of_le_of_finrank_le
  · rw [parabolicSubalgebra, Submodule.map_sup, P.rootSpace_zero_eq_leviLie]
    exact sup_le_sup hlevi hnil
  · exact (LinearEquiv.finrank_map_eq (ambientAdjoint R (k : G)) P.parabolicSubalgebra).ge

private theorem chamber_trace_max_strict (hP : P.IsMinimal) (hR : R.IsInnerType)
    (H D : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H)
    (hD : ∀ α ∈ P.positiveRoots, 0 < α D) (k : R.maximalCompact) :
    involutionTraceForm R.dagger (R.ad (k : G) H) D ≤
      involutionTraceForm R.dagger (H : 𝔸) D := by
  let X : R.lieAlgebra := ⟨H, P.splitPart_le H.property⟩
  let V : R.lieAlgebra := ⟨D, P.splitPart_le D.property⟩
  let B := involutionTraceForm R.dagger
  let F (j : R.maximalCompact) := B (R.adjoint (j : G) X : R.lieAlgebra) V
  have hCont : Continuous F := by
    have hUnits : Continuous (fun j : R.maximalCompact => R.toUnits (j : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hAd : Continuous (fun j : R.maximalCompact => (R.adjoint (j : G) X : 𝔸)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hUnits).mul continuous_const).mul
        (Units.continuous_val.comp hUnits.inv)
    exact ((B.flip (V : 𝔸)).continuous_of_finiteDimensional).comp hAd
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨j, _, hj⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set R.maximalCompact).Nonempty) hCont.continuousOn
  let Y := R.adjoint (j : G) X
  have hY : Y ∈ R.pSpace := adjoint_mem_pSpace R j (R.mem_pSpace.mpr (P.dagger_eq H H.property))
  have hMax (i : R.maximalCompact) : B (R.adjoint (i : G) Y : R.lieAlgebra) V ≤ B (Y : 𝔸) V := by
    have hm : F (i * j) ≤ F j := hj (Set.mem_univ _)
    simpa only [F, Y, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hm
  obtain ⟨hc, hs⟩ := trace_max_conditions R Y V hY (R.mem_pSpace.mpr (P.dagger_eq D D.property)) hMax
  have hc' : (D : 𝔸) * (Y : 𝔸) = Y * D := (sub_eq_zero.mp (congrArg Subtype.val hc)).symm
  have hL := P.mem_leviLie_of_commute_openChamber hD Y.property hc'
  let T : P.splitPart := ⟨Y, hP _ Y.property (R.mem_pSpace.mp hY)
    (fun U hU => ((P.mem_leviLie.mp hL).2 U hU).eq.symm)⟩
  have hT (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots) : 0 ≤ α T := by
    obtain ⟨Z, hZ, hZ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
    obtain ⟨hZLie, hZEig⟩ := P.mem_rootSpace.mp hZ
    exact hs ⟨Z, hZLie⟩ (α T) (α D) (fun hz => hZ₀ (congrArg Subtype.val hz))
      (Subtype.ext (hZEig T)) (Subtype.ext (hZEig D)) (hD α hα)
  have hAd : R.ad (j : G) H = T := by
    change R.ad (j : G) H = (R.adjoint (j : G) X : 𝔸)
    rw [R.ad_apply, R.coe_adjoint_apply]
  have hjP := P.ad_mem_parabolic_of_chamber hP hH hT j hAd
  have hfix := (P.mem_leviSubgroup.mp (P.mem_leviSubgroup_of_mem_maximalCompact
    adjointTorusCentralizerStatement hR j.property hjP)) H H.property
  have h := hj (Set.mem_univ k)
  change B (R.adjoint (k : G) X : 𝔸) D ≤ B (R.adjoint (j : G) X : 𝔸) D at h
  simpa only [R.coe_adjoint_apply, ← R.ad_apply, X, hfix] using h

/-- Two vectors in the closed minimal chamber maximize the trace pairing in the
compact orbit of either vector. -/
theorem chamber_trace_max (hP : P.IsMinimal) (hR : R.IsInnerType)
    (H D : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 ≤ α H)
    (hD : ∀ α ∈ P.positiveRoots, 0 ≤ α D) (k : R.maximalCompact) :
    traceForm (D : 𝔸) (R.ad (k : G) H) ≤ traceForm (D : 𝔸) H := by
  let U (X : P.splitPart) (t : ℝ) := X + t • P.regularElement
  let f (t : ℝ) := involutionTraceForm R.dagger (R.ad (k : G) (U H t)) (U D t)
  let g (t : ℝ) := involutionTraceForm R.dagger (U H t) (U D t)
  have hU (X : P.splitPart) : Continuous (fun t : ℝ => (U X t : 𝔸)) :=
    continuous_subtype_val.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hB := (involutionTraceForm R.dagger).toContinuousBilinearMap.continuous₂
  have hf : Continuous f := hB.comp (((R.ad (k : G)).continuous_of_finiteDimensional.comp (hU H)).prodMk (hU D))
  have hg : Continuous g := hB.comp ((hU H).prodMk (hU D))
  have hfg : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hp (X : P.splitPart) (hX : ∀ α ∈ P.positiveRoots, 0 ≤ α X)
        (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots) : 0 < α (U X t) := by
      simpa only [U, map_add, map_smul, smul_eq_mul] using
        add_pos_of_nonneg_of_pos (hX α hα) (mul_pos ht' hα.2)
    exact P.chamber_trace_max_strict hP hR (U H t) (U D t) (hp H hH) (hp D hD) k
  have h : f 0 ≤ g 0 := le_of_tendsto_of_tendsto hf.continuousWithinAt hg.continuousWithinAt hfg
  simp only [f, g, U, zero_smul, add_zero] at h
  rw [involutionTraceForm_comm _ _ (D : 𝔸),
    involutionTraceForm_comm _ (H : 𝔸) (D : 𝔸),
    P.involutionTraceForm_of_split _ D.property, P.involutionTraceForm_of_split _ D.property,
    traceForm_comm (R.ad (k : G) H), traceForm_comm (H : 𝔸)] at h
  linarith

end Langlands.RealReductive.ParabolicPair
