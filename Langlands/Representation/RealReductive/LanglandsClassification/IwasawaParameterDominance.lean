import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.IwasawaProjectionDerivative
import Langlands.Representation.RealReductive.LanglandsClassification.MinimalIwasawaCoordinates
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.PositiveCartanChamber
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Dominance of a closed chamber weight on an Iwasawa ray -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura
open scoped ContDiff Manifold

namespace Langlands.RealReductive.ParabolicPair

open private ambientAdjoint from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
open private adjoint_mem_pSpace trace_max_conditions from
  Langlands.Representation.RealReductive.PositiveCartanChamber

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private def nonnegativeAdjointSpace (R : RealReductiveGroup 𝔸 G) (X : 𝔸) : Submodule ℝ 𝔸 :=
  ⨆ (μ : ℝ) (_ : 0 ≤ μ), R.lieAlgebra.toSubmodule ⊓ (adOp X).eigenspace μ

private theorem map_nonnegativeAdjointSpace_le (g : G) (X : 𝔸) :
    (nonnegativeAdjointSpace R X).map (R.ad g) ≤ nonnegativeAdjointSpace R (R.ad g X) := by
  simp only [nonnegativeAdjointSpace, Submodule.map_iSup]
  refine iSup₂_le fun μ hμ => le_trans ?_
    (le_iSup₂ (f := fun μ (_ : 0 ≤ μ) => R.lieAlgebra.toSubmodule ⊓
      (adOp (R.ad g X)).eigenspace μ) μ hμ)
  rintro _ ⟨Y, hY, rfl⟩
  refine ⟨R.ad_mem_lieAlgebra_of_mem g hY.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
  have h := congrArg (R.ad g) (Module.End.mem_eigenspace_iff.mp hY.2)
  simpa only [adOp_apply, map_sub, R.ad_map_mul, map_smul] using h

private theorem map_nonnegativeAdjointSpace (g : G) (X : 𝔸) :
    (nonnegativeAdjointSpace R X).map (R.ad g) = nonnegativeAdjointSpace R (R.ad g X) := by
  refine le_antisymm (map_nonnegativeAdjointSpace_le g X) ?_
  have hc : (R.ad g).comp (R.ad g⁻¹) = LinearMap.id := LinearMap.ext (R.ad_ad_inv g)
  have hi : R.ad g⁻¹ (R.ad g X) = X := by
    simpa only [inv_inv] using R.ad_ad_inv g⁻¹ X
  have hl := Submodule.map_mono (f := R.ad g)
    (map_nonnegativeAdjointSpace_le (R := R) g⁻¹ (R.ad g X))
  rwa [← Submodule.map_comp, hc, Submodule.map_id, hi] at hl

private theorem parabolicSubalgebra_le_nonnegativeAdjointSpace (H : P.splitPart)
    (hH : ∀ α ∈ P.positiveRoots, 0 ≤ α H) :
    P.parabolicSubalgebra ≤ nonnegativeAdjointSpace R H := by
  have hα (α : Module.Dual ℝ P.splitPart) (hα : 0 ≤ α H) :
      P.rootSpace α ≤ nonnegativeAdjointSpace R H := fun Y hY =>
    (le_iSup₂ (f := fun μ (_ : 0 ≤ μ) => R.lieAlgebra.toSubmodule ⊓
      (adOp (H : 𝔸)).eigenspace μ) (α H) hα) ⟨(P.mem_rootSpace.mp hY).1,
        Module.End.mem_eigenspace_iff.mpr ((P.mem_rootSpace.mp hY).2 H)⟩
  exact sup_le (hα 0 (by rw [LinearMap.zero_apply])) (iSup₂_le fun α ha => hα α (hH α ha))

private theorem parabolicSubalgebra_eq_nonnegativeAdjointSpace (H : P.splitPart)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
    P.parabolicSubalgebra = nonnegativeAdjointSpace R H := by
  refine le_antisymm (P.parabolicSubalgebra_le_nonnegativeAdjointSpace H
    (fun α ha => (hH α ha).le)) (iSup₂_le fun μ hμ => ?_)
  rcases lt_or_eq_of_le hμ with hμ | rfl
  · exact (le_iSup₂ (f := fun μ (_ : 0 < μ) => R.lieAlgebra.toSubmodule ⊓
      (adOp (H : 𝔸)).eigenspace μ) μ hμ).trans
      ((P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH).ge.trans le_sup_right)
  · rw [← P.zeroRootSpace_eq_lieAdEigenspace_of_openChamber hH]
    exact le_sup_left

private theorem traceForm_ad_le_of_open (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (A H : P.splitPart) (hA : ∀ α ∈ P.positiveRoots, 0 < α A)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) (k : R.maximalCompact) :
    traceForm (A : 𝔸) (R.ad (k : G) H) ≤ traceForm (A : 𝔸) H := by
  let D := P.splitLieInclusion A
  let X := P.splitLieInclusion H
  have hD : D ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq A A.property)
  have hX : X ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq H H.property)
  let f (k : R.maximalCompact) := involutionTraceForm R.dagger (R.adjoint (k : G) X : 𝔸) D
  have hf : Continuous f := by
    have hU : Continuous (fun j : R.maximalCompact => R.toUnits (j : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hAd : Continuous (fun j : R.maximalCompact => (R.adjoint (j : G) X : 𝔸)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hU).mul continuous_const).mul
        (Units.continuous_val.comp hU.inv)
    exact (((involutionTraceForm R.dagger).flip (D : 𝔸)).continuous_of_finiteDimensional).comp hAd
  obtain ⟨j, -, hj⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set R.maximalCompact).Nonempty) hf.continuousOn
  let T := R.adjoint (j : G) X
  have hT : T ∈ R.pSpace := adjoint_mem_pSpace R j hX
  have hMax (l : R.maximalCompact) : involutionTraceForm R.dagger (R.adjoint (l : G) T : 𝔸) D ≤
      involutionTraceForm R.dagger (T : 𝔸) D := by
    have hl : f (l * j) ≤ f j := hj (Set.mem_univ _)
    simpa only [f, T, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hl
  obtain ⟨hcomm, hroots⟩ := trace_max_conditions R T D hT hD hMax
  have hcentral : (T : 𝔸) ∈ P.rootSpace 0 := by
    rw [P.zeroRootSpace_eq_lieAdEigenspace_of_openChamber hA]
    refine ⟨T.property, Module.End.mem_eigenspace_iff.mpr ?_⟩
    have hzero : ⁅D, T⁆ = 0 := by rw [← lie_skew, hcomm, neg_zero]
    rw [zero_smul]
    change (↑(⁅D, T⁆ : R.lieAlgebra) : 𝔸) = ((0 : R.lieAlgebra) : 𝔸)
    rw [hzero]
  have hsplit : (T : 𝔸) ∈ P.splitPart := by
    refine hmin T T.property (R.mem_pSpace.mp hT) (fun U hU => sub_eq_zero.mp ?_)
    simpa only [LinearMap.zero_apply, zero_smul] using (P.mem_rootSpace.mp hcentral).2 ⟨U, hU⟩
  let T₀ : P.splitPart := ⟨T, hsplit⟩
  have hT₀ : ∀ α ∈ P.positiveRoots, 0 ≤ α T₀ := by
    intro α hα
    obtain ⟨Y, hY, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
    let Y₀ : R.lieAlgebra := ⟨Y, (P.mem_rootSpace.mp hY).1⟩
    exact hroots Y₀ (α T₀) (α A) (fun hz => hn (congrArg Subtype.val hz))
      (Subtype.ext ((P.mem_rootSpace.mp hY).2 T₀))
      (Subtype.ext ((P.mem_rootSpace.mp hY).2 A)) (hA α hα)
  have hAd : R.ad (j : G) (H : 𝔸) = (T₀ : 𝔸) := by
    change R.ad (j : G) (X : 𝔸) = (R.adjoint (j : G) X : 𝔸)
    rw [R.ad_apply, R.coe_adjoint_apply]
  have hmap : P.parabolicSubalgebra.map (R.ad (j : G)) = nonnegativeAdjointSpace R T₀ := by
    rw [P.parabolicSubalgebra_eq_nonnegativeAdjointSpace H hH, map_nonnegativeAdjointSpace, hAd]
  have hdim := (ambientAdjoint R (j : G)).finrank_map_eq P.parabolicSubalgebra
  change Module.finrank ℝ (P.parabolicSubalgebra.map (R.ad (j : G))) =
    Module.finrank ℝ P.parabolicSubalgebra at hdim
  rw [hmap] at hdim
  have heq := Submodule.eq_of_le_of_finrank_le
    (P.parabolicSubalgebra_le_nonnegativeAdjointSpace T₀ hT₀) hdim.le
  have hjP : (j : G) ∈ P.parabolicSubgroup := hmap.trans heq.symm
  have hjL := P.mem_leviSubgroup_of_mem_maximalCompact adjointTorusCentralizerStatement hR
    j.property hjP
  have hfix := P.mem_leviSubgroup.mp hjL H H.property
  have hbound : f k ≤ f j := hj (Set.mem_univ _)
  have hfk : f k = 2 * traceForm (A : 𝔸) (R.ad (k : G) H) := by
    change involutionTraceForm R.dagger (R.adjoint (k : G) X : 𝔸) A = _
    rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ A.property, traceForm_comm,
      R.coe_adjoint_apply, R.ad_apply]
    rfl
  have hfj : f j = 2 * traceForm (A : 𝔸) (H : 𝔸) := by
    change involutionTraceForm R.dagger (R.adjoint (j : G) X : 𝔸) A = _
    rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ A.property, traceForm_comm,
      ← hAd, hfix]
  linarith

private theorem linear_le_on_closedChamber (L M : Module.Dual ℝ P.splitPart)
    (h : ∀ X : P.splitPart, (∀ α ∈ P.positiveRoots, 0 < α X) → L X ≤ M X)
    (X : P.splitPart) (hX : ∀ α ∈ P.positiveRoots, 0 ≤ α X) : L X ≤ M X := by
  let f (s : ℝ) := X + s • P.regularElement
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hclosed : IsClosed {s : ℝ | L (f s) ≤ M (f s)} :=
    isClosed_le (L.continuous_of_finiteDimensional.comp hf) (M.continuous_of_finiteDimensional.comp hf)
  have hsub : Set.Ioi (0 : ℝ) ⊆ {s : ℝ | L (f s) ≤ M (f s)} := by
    intro s hs
    apply h (f s)
    intro α hα
    simp only [f, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hX α hα) (mul_pos hs hα.2)
  have hzero := closure_minimal hsub hclosed (show (0 : ℝ) ∈ closure (Set.Ioi 0) by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
  simpa only [Set.mem_ofPred_eq, f, zero_smul, add_zero] using hzero

/-- In the closed minimal chamber, the trace pairing with `A` is maximal
at `H` on the compact adjoint orbit of `H`. -/
theorem traceForm_ad_le_of_closed (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (A H : P.splitPart) (hA : ∀ α ∈ P.positiveRoots, 0 ≤ α A)
    (hH : ∀ α ∈ P.positiveRoots, 0 ≤ α H) (k : R.maximalCompact) :
    traceForm (A : 𝔸) (R.ad (k : G) H) ≤ traceForm (A : 𝔸) H := by
  have hOpen (D : P.splitPart) (hD : ∀ α ∈ P.positiveRoots, 0 < α D) :
      traceForm (D : 𝔸) (R.ad (k : G) H) ≤ traceForm (D : 𝔸) H :=
    P.linear_le_on_closedChamber
      ((traceFormLinearRight (D : 𝔸)).comp ((R.ad (k : G)).comp P.splitPart.subtype))
      ((traceFormLinearRight (D : 𝔸)).comp P.splitPart.subtype)
      (fun X hX => P.traceForm_ad_le_of_open hR hmin D X hD hX k) H hH
  rw [traceForm_comm (A : 𝔸) _, traceForm_comm (A : 𝔸) (H : 𝔸)]
  exact P.linear_le_on_closedChamber
    ((traceFormLinearRight (R.ad (k : G) H)).comp P.splitPart.subtype)
    ((traceFormLinearRight (H : 𝔸)).comp P.splitPart.subtype)
    (fun D hD => by
      change traceForm (R.ad (k : G) H) D ≤ traceForm (H : 𝔸) D
      rw [traceForm_comm _ (D : 𝔸), traceForm_comm (H : 𝔸) (D : 𝔸)]
      exact hOpen D hD) A hA

private theorem contDiff_projection_exp (d : R.IwasawaCoordinates) :
    ContDiff ℝ ∞ (fun Y : R.lieAlgebra => d.projection (R.exp Y)) := by
  let := R.expChartedSpace
  let := R.compactChartedSpace
  let := R.rangeChartedSpace
  obtain ⟨Ψ, hΨ⟩ :=
    (iwasawaDecomposition 𝔸 G R d.split d.isMaximalAbelian d.direction d.isRegular).2
  have hhome : Ψ.toHomeomorph = d.homeomorph :=
    Homeomorph.ext (congrFun (hΨ.trans d.homeomorph_eq_iwasawaMap.symm))
  have hp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, d.split) ∞ d.projection := by
    change ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, d.split) ∞
      (fun g => (d.homeomorph.symm g).1)
    rw [← hhome]
    exact contMDiff_fst.comp Ψ.symm.contMDiff
  have he : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
    (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  exact (hp.comp he).contDiff

private theorem hasFDerivAt_parameter_projection_exp (hmin : P.IsMinimal) (A : P.splitPart) :
    let d := P.minimalIwasawaCoordinates hmin
    let L := (traceFormLinearRight (A : 𝔸)).comp R.lieAlgebra.subtype
    HasFDerivAt (fun Y : R.lieAlgebra => L (d.projection (R.exp Y)))
      L.toContinuousLinearMap 0 := by
  intro d L
  let f (Y : R.lieAlgebra) := L (d.projection (R.exp Y))
  let F := fderiv ℝ f 0
  have hf : HasFDerivAt f F 0 :=
    ((L.comp d.split.toSubmodule.subtype).toContinuousLinearMap.contDiff.comp
      (contDiff_projection_exp d)).differentiable (by simp) |>.differentiableAt.hasFDerivAt
  have hline (Y : R.lieAlgebra) : HasDerivAt (fun t : ℝ => f (t • Y)) (F Y) 0 := by
    have ht : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const Y
    exact hf.comp_hasDerivAt_of_eq 0 ht (zero_smul _ _).symm
  have hsplit (X : d.split) : F X = L X := by
    have hproj (t : ℝ) : d.projection (R.exp (t • (X : R.lieAlgebra))) = t • X := by
      simpa only [SetLike.val_smul, ZeroMemClass.coe_zero, R.exp_zero, Subgroup.coe_one, mul_one]
        using d.projection_factors (t • X) 0 1
    have h := hline X
    simp only [f, hproj, SetLike.val_smul, map_smul, smul_eq_mul] at h
    exact h.unique (by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (L X))
  let n := R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
  have hnil (Y : n) : F Y = L Y := by
    have hproj (t : ℝ) : d.projection (R.exp (t • (Y : R.lieAlgebra))) = 0 := by
      simpa only [SetLike.val_smul, ZeroMemClass.coe_zero, R.exp_zero, Subgroup.coe_one,
        one_mul, mul_one] using d.projection_factors 0 (t • Y) 1
    have h := hline Y
    simp only [f, hproj, ZeroMemClass.coe_zero, map_zero] at h
    have hY := Y.property
    change (Y : R.lieAlgebra) ∈ R.iwasawaNilpotentSpace P.regularLie at hY
    rw [← P.nilradical_comap_eq_iwasawaNilpotentSpace] at hY
    have hz := P.involutionTraceForm_nilradical_leviLie hY (P.splitPart_le_leviLie A.property)
    rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ A.property, traceForm_comm] at hz
    change 2 * traceForm (A : 𝔸) ((Y : R.lieAlgebra) : 𝔸) = 0 at hz
    change F Y = traceForm (A : 𝔸) ((Y : R.lieAlgebra) : 𝔸)
    rw [h.unique (hasDerivAt_const _ _)]
    linarith
  have hcompact (Z : R.lieAlgebra) (hZ : Z ∈ R.realKAlgebra) : F Z = L Z := by
    have hproj (t : ℝ) : d.projection (R.exp (t • Z)) = 0 :=
      d.projection_coe_compact ⟨_, R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hZ)⟩
    have h := hline Z
    simp only [f, hproj, ZeroMemClass.coe_zero, map_zero] at h
    have hz := involutionTraceForm_dagger R (A : 𝔸) (Z : 𝔸)
    rw [P.dagger_eq _ A.property, R.mem_realKAlgebra.mp hZ, map_neg,
      P.involutionTraceForm_of_split _ A.property, traceForm_comm] at hz
    change F Z = traceForm (A : 𝔸) (Z : 𝔸)
    rw [h.unique (hasDerivAt_const _ _)]
    linarith
  have heq : F = L.toContinuousLinearMap := by
    ext1 W
    have hW : W ∈ (d.split.toSubmodule ⊔ n) ⊔ R.realKAlgebra.toSubmodule :=
      (R.isCompl_iwasawaSpace_realKAlgebra d.isMaximalAbelian d.direction d.isRegular).sup_eq_top.symm ▸
        Submodule.mem_top
    obtain ⟨U, hU, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hW
    obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hU
    change F (X + Y + Z) = L (X + Y + Z)
    rw [map_add, map_add, map_add, map_add, hsplit ⟨X, hX⟩, hnil ⟨Y, hY⟩, hcompact Z hZ]
  exact heq ▸ hf

/-- The trace pairing of the Iwasawa projection on a compactly translated
closed-chamber ray is bounded by its value on the ray. -/
theorem traceForm_projection_le_of_closed (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (A H : P.splitPart) (hA : ∀ α ∈ P.positiveRoots, 0 ≤ α A)
    (hH : ∀ α ∈ P.positiveRoots, 0 ≤ α H) (k : R.maximalCompact) (t : ℝ) (ht : 0 ≤ t) :
    let d := P.minimalIwasawaCoordinates hmin
    let X := P.minimalIwasawaSplitEquiv hmin H
    traceForm (A : 𝔸) (((d.projection ((k : G) * R.exp (t • (X : R.lieAlgebra))) :
      d.split) : R.lieAlgebra) : 𝔸) ≤ t * traceForm (A : 𝔸) (H : 𝔸) := by
  intro d X
  let L := (traceFormLinearRight (A : 𝔸)).comp R.lieAlgebra.subtype
  let f (s : ℝ) := L (d.projection ((k : G) * R.exp (s • (X : R.lieAlgebra))))
  let b := traceForm (A : 𝔸) (H : 𝔸)
  let F (s : ℝ) := s * b - f s
  have hderiv (r : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt F c r := by
    obtain ⟨B, Y, l, hl⟩ := d.exists_iwasawa_factors ((k : G) * R.exp (r • (X : R.lieAlgebra)))
    let V := R.adjoint (l : G) (X : R.lieAlgebra)
    have hval (s : ℝ) : d.projection ((k : G) * R.exp (s • (X : R.lieAlgebra))) =
        B + d.projection (R.exp ((s - r) • V)) := by
      have hs : s • X = r • X + (s - r) • X := by
        rw [← add_smul]
        congr 1
        ring
      change d.projection ((k : G) * R.exp ((s • X : d.split) : R.lieAlgebra)) = _
      rw [hs, d.exp_split_add, ← mul_assoc, SetLike.val_smul, hl]
      simp only [mul_assoc, d.projection_exp_split_mul, d.projection_exp_nilpotent_mul,
        d.projection_compact_mul_exp, SetLike.val_smul, map_smul, V]
    have hv : HasDerivAt (fun s : ℝ => (s - r) • V) V r := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id r).sub_const r).smul_const V
    have hf := (P.hasFDerivAt_parameter_projection_exp hmin A).comp_hasDerivAt_of_eq r hv (by simp)
    change HasDerivAt (fun s : ℝ => L (d.projection (R.exp ((s - r) • V)))) (L V) r at hf
    have hf' : HasDerivAt f (L V) r := by
      convert hf.const_add (L B) using 1
      funext s
      change L (d.projection ((k : G) * R.exp (s • (X : R.lieAlgebra)))) = _
      rw [hval]
      exact L.map_add (B : R.lieAlgebra) _
    have hb : HasDerivAt (fun s : ℝ => s * b) b r := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id r).mul_const b
    refine ⟨b - L V, sub_nonneg.mpr ?_, hb.sub hf'⟩
    change traceForm (A : 𝔸) (V : 𝔸) ≤ b
    rw [show (V : 𝔸) = R.ad (l : G) H by
      rw [R.coe_adjoint_apply, R.ad_apply]
      rfl]
    exact P.traceForm_ad_le_of_closed hR hmin A H hA hH l
  have hmono : Monotone F := monotone_of_deriv_nonneg
    (fun r => (hderiv r).choose_spec.2.differentiableAt)
    (fun r => (hderiv r).choose_spec.2.deriv.symm ▸ (hderiv r).choose_spec.1)
  have hzero : F 0 = 0 := by
    simp [F, f, R.exp_zero, d.projection_coe_compact]
  have hb := hmono ht
  rw [hzero] at hb
  exact sub_nonneg.mp hb

end Langlands.RealReductive.ParabolicPair
