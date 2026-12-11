import Langlands.Representation.RealReductive.IwasawaProjectionDerivative
import Langlands.Representation.RealReductive.LanglandsClassification.MinimalChamberTraceMaximum
import Langlands.Representation.RealReductive.LanglandsClassification.MinimalSplitIwasawaWeight

/-! # Monotonicity of dominant split weights under conjugation -/

set_option autoImplicit false

noncomputable section

open Filter Function Langlands.LinearLieGroup Langlands.Shimura
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (hP : P.IsMinimal)

local notation "d" => P.minimalIwasawaCoordinates hP

private def iwasawaSplitTrace (D : P.splitPart) : Module.Dual ℝ (d).split :=
  ((regularTrace 𝔸).comp (LinearMap.mulLeft ℝ (D : 𝔸))).comp
    (R.lieAlgebra.toSubmodule.subtype.comp (d).split.toSubmodule.subtype)

private theorem iwasawaSplitTrace_apply (D : P.splitPart) (X : (d).split) :
    P.iwasawaSplitTrace hP D X = traceForm (D : 𝔸) ((X : R.lieAlgebra) : 𝔸) := rfl

private theorem contDiff_trace_projection_exp (D : P.splitPart) :
    ContDiff ℝ ∞ (fun Y : R.lieAlgebra => P.iwasawaSplitTrace hP D ((d).projection (R.exp Y))) := by
  let := R.expChartedSpace
  let := R.compactChartedSpace
  let := R.rangeChartedSpace
  obtain ⟨Ψ, hΨ⟩ :=
    (iwasawaDecomposition 𝔸 G R (d).split (d).isMaximalAbelian (d).direction (d).isRegular).2
  have hhome : Ψ.toHomeomorph = (d).homeomorph :=
    Homeomorph.ext (congrFun (hΨ.trans (d).homeomorph_eq_iwasawaMap.symm))
  have hp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, (d).split) ∞ (d).projection := by
    have h := contMDiff_fst.comp Ψ.symm.contMDiff
    change ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, (d).split) ∞
      (fun g => (Ψ.toHomeomorph.symm g).1) at h
    change ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, (d).split) ∞
      (fun g => ((d).homeomorph.symm g).1)
    rwa [← hhome]
  have he : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
    (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  exact ((P.iwasawaSplitTrace hP D).toContinuousLinearMap.contDiff.contMDiff.comp
    (hp.comp he)).contDiff

private theorem hasDerivAt_trace_projection_exp (D : P.splitPart) (Z : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => P.iwasawaSplitTrace hP D ((d).projection (R.exp (t • Z))))
      (traceForm (D : 𝔸) Z) 0 := by
  let ℓ := P.iwasawaSplitTrace hP D
  let F (Y : R.lieAlgebra) := ℓ ((d).projection (R.exp Y))
  let L := fderiv ℝ F 0
  have hF : HasFDerivAt F L 0 :=
    ((P.contDiff_trace_projection_exp hP D).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hl (Y : R.lieAlgebra) :
      HasDerivAt (fun t : ℝ => ℓ ((d).projection (R.exp (t • Y)))) (L Y) 0 := by
    have hy : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const Y
    exact hF.comp_hasDerivAt_of_eq 0 hy (by simp)
  have hb (X : (d).split) : L (X : R.lieAlgebra) = ℓ X := by
    have hp (t : ℝ) : (d).projection (R.exp (t • (X : R.lieAlgebra))) = t • X := by
      simpa only [SetLike.val_smul, ZeroMemClass.coe_zero, R.exp_zero, Subgroup.coe_one, mul_one]
        using (d).projection_factors (t • X) 0 1
    have hs := hl (X : R.lieAlgebra)
    simp_rw [hp, map_smul, smul_eq_mul] at hs
    exact hs.unique (by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (ℓ X))
  have hn (Y : R.iwasawaNilpotentSpace ((d).direction : R.lieAlgebra)) :
      L (Y : R.lieAlgebra) = 0 := by
    have hp (t : ℝ) : (d).projection (R.exp (t • (Y : R.lieAlgebra))) = 0 := by
      simpa only [SetLike.val_smul, ZeroMemClass.coe_zero, R.exp_zero, Subgroup.coe_one, one_mul,
        mul_one] using (d).projection_factors 0 (t • Y) 1
    have hs := hl (Y : R.lieAlgebra)
    simp_rw [hp, map_zero] at hs
    exact hs.unique (hasDerivAt_const _ _)
  have hk (Y : R.lieAlgebra) (hY : Y ∈ R.realKAlgebra) : L Y = 0 := by
    have hp (t : ℝ) : (d).projection (R.exp (t • Y)) = 0 :=
      (d).projection_coe_compact ⟨_, R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hY)⟩
    have hs := hl Y
    simp_rw [hp, map_zero] at hs
    exact hs.unique (hasDerivAt_const _ _)
  have htN (Y : R.iwasawaNilpotentSpace ((d).direction : R.lieAlgebra)) :
      traceForm (D : 𝔸) ((Y : R.lieAlgebra) : 𝔸) = 0 := by
    have he := P.involutionTraceForm_nilradical_leviLie
      (P.iwasawaNilpotentSpace_le_nilradical ⟨Y, Y.property, rfl⟩)
      (P.splitPart_le_leviLie D.property)
    rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ D.property,
      traceForm_comm] at he
    change 2 * traceForm (D : 𝔸) ((Y : R.lieAlgebra) : 𝔸) = 0 at he
    linarith
  have htK (Y : R.lieAlgebra) (hY : Y ∈ R.realKAlgebra) :
      traceForm (D : 𝔸) (Y : 𝔸) = 0 := by
    have he := involutionTraceForm_dagger R (D : 𝔸) (Y : 𝔸)
    rw [P.dagger_eq _ D.property, R.mem_realKAlgebra.mp hY, map_neg, P.involutionTraceForm_of_split _ D.property,
      traceForm_comm] at he
    linarith
  have hc := R.isCompl_iwasawaSpace_realKAlgebra (d).isMaximalAbelian (d).direction (d).isRegular
  have hmem : Z ∈ ((d).split.toSubmodule ⊔ R.iwasawaNilpotentSpace ((d).direction : R.lieAlgebra)) ⊔
      R.realKAlgebra.toSubmodule := by
    rw [hc.sup_eq_top]
    trivial
  obtain ⟨U, hU, Y, hY, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨X, hX, W, hW, rfl⟩ := Submodule.mem_sup.mp hU
  convert hl (X + W + Y) using 1
  rw [map_add, map_add, hb ⟨X, hX⟩, hn ⟨W, hW⟩, hk Y hY, add_zero, add_zero]
  change traceForm (D : 𝔸) ((X : 𝔸) + W + Y) = ℓ ⟨X, hX⟩
  rw [traceForm_add_right, traceForm_add_right, htN ⟨W, hW⟩, htK Y hY, add_zero, add_zero]
  rfl

private theorem hasDerivAt_trace_projection_mul_exp (D : P.splitPart) (g : G) (Z : (d).split)
    (t : ℝ) {B : (d).split} {Y : R.iwasawaNilpotentSpace ((d).direction : R.lieAlgebra)}
    {k : R.maximalCompact}
    (h : g * R.exp (t • (Z : R.lieAlgebra)) =
      R.exp (B : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) * (k : G)) :
    HasDerivAt (fun s : ℝ => P.iwasawaSplitTrace hP D ((d).projection (g * R.exp (s • (Z : R.lieAlgebra)))))
      (traceForm (D : 𝔸) (R.adjoint (k : G) (Z : R.lieAlgebra) : R.lieAlgebra)) t := by
  let ℓ := P.iwasawaSplitTrace hP D
  have hval (s : ℝ) : (d).projection (g * R.exp (s • (Z : R.lieAlgebra))) =
      B + (d).projection (R.exp ((s - t) • R.adjoint (k : G) (Z : R.lieAlgebra))) := by
    have hs : s • Z = t • Z + (s - t) • Z := by rw [← add_smul]; congr 1; ring
    change (d).projection (g * R.exp ((s • Z : (d).split) : R.lieAlgebra)) = _
    rw [hs, (d).exp_split_add, ← mul_assoc, SetLike.val_smul, h]
    simp only [mul_assoc, (d).projection_exp_split_mul, (d).projection_exp_nilpotent_mul,
      (d).projection_compact_mul_exp, SetLike.val_smul, map_smul]
  have hs := (P.hasDerivAt_trace_projection_exp hP D
    (R.adjoint (k : G) (Z : R.lieAlgebra))).comp_of_eq t
      ((hasDerivAt_id t).sub_const t) (by simp)
  have hw := (by simpa only [id_eq, mul_one, Function.comp_def] using hs :
    HasDerivAt (fun s : ℝ => ℓ ((d).projection (R.exp ((s - t) • R.adjoint (k : G) (Z : R.lieAlgebra)))))
      (traceForm (D : 𝔸) (R.adjoint (k : G) (Z : R.lieAlgebra) : R.lieAlgebra)) t).const_add (ℓ B)
  simpa only [hval, map_add, ℓ] using hw

include hP in
/-- For two vectors in the closed positive chamber, the split weight paired
with one is antitone under conjugation by the ray generated by the other. -/
theorem antitone_traceForm_inductionSplitCoord_conj (hR : R.IsInnerType)
    (H D : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 ≤ α H)
    (hD : ∀ α ∈ P.positiveRoots, 0 ≤ α D) (g : G) :
    Antitone (fun t : ℝ => traceForm (D : 𝔸) (P.inductionSplitCoord
      ((P.splitPartExp (t • H) : G) * g * (P.splitPartExp (t • H) : G)⁻¹))) := by
  let U : (d).split := ⟨⟨H, P.splitPart_le H.property⟩, H.property⟩
  let ℓ := P.iwasawaSplitTrace hP D
  let f (t : ℝ) := -t * ℓ U - ℓ ((d).projection (g⁻¹ * R.exp (t • (-(U : R.lieAlgebra)))))
  have hf (t : ℝ) : ∃ v, v ≤ 0 ∧ HasDerivAt f v t := by
    obtain ⟨B, Y, k, hk⟩ := (d).exists_iwasawa_factors (g⁻¹ * R.exp (t • (-(U : R.lieAlgebra))))
    have h := P.hasDerivAt_trace_projection_mul_exp hP D g⁻¹ (-U) t hk
    have hr := P.chamber_trace_max hP hR H D hH hD k
    let c := traceForm (D : 𝔸) (R.ad (k : G) H)
    have he : traceForm (D : 𝔸) (R.adjoint (k : G) ((-U : (d).split) : R.lieAlgebra) :
        R.lieAlgebra) = -c := by
      rw [NegMemClass.coe_neg, map_neg, NegMemClass.coe_neg]
      have ht := traceForm_smul_right (-1) ((R.adjoint (k : G) (U : R.lieAlgebra) : R.lieAlgebra) : 𝔸) (D : 𝔸)
      simpa only [neg_one_smul, neg_one_mul, R.coe_adjoint_apply, ← R.ad_apply, U, c] using ht
    refine ⟨-ℓ U + c, ?_, ?_⟩
    · change -P.iwasawaSplitTrace hP D U + c ≤ 0
      rw [P.iwasawaSplitTrace_apply]
      change -traceForm (D : 𝔸) H + traceForm (D : 𝔸) (R.ad (k : G) H) ≤ 0
      linarith only [hr]
    · have hp := ((hasDerivAt_id t).neg.mul_const (ℓ U)).sub h
      change HasDerivAt f ((-1) * ℓ U -
        traceForm (D : 𝔸) (R.adjoint (k : G) ((-U : (d).split) : R.lieAlgebra) : R.lieAlgebra)) t at hp
      simpa only [neg_one_mul, he, sub_neg_eq_add] using hp
  have hm : Antitone f := antitone_of_deriv_nonpos
    (fun t => (hf t).choose_spec.2.differentiableAt)
    (fun t => by rw [(hf t).choose_spec.2.deriv]; exact (hf t).choose_spec.1)
  have hv (t : ℝ) : f t = traceForm (D : 𝔸) (P.inductionSplitCoord
      ((P.splitPartExp (t • H) : G) * g * (P.splitPartExp (t • H) : G)⁻¹)) := by
    let a : G := P.splitPartExp (t • H)
    have ha : a = R.exp ((t • U : (d).split) : R.lieAlgebra) := rfl
    have hai : a⁻¹ = R.exp (t • (-(U : R.lieAlgebra))) := by
      rw [ha, ← R.exp_neg, SetLike.val_smul, smul_neg]
    change f t = traceForm (D : 𝔸) (P.inductionSplitCoord (a * g * a⁻¹))
    rw [show a * g * a⁻¹ = (a * (g⁻¹ * a⁻¹))⁻¹ by group,
      P.inductionSplitCoord_inv_eq_neg_projection hP, ha, (d).projection_exp_split_mul]
    change f t = ℓ (-(t • U + (d).projection (g⁻¹ * a⁻¹)))
    rw [map_neg, map_add, map_smul, smul_eq_mul, hai]
    dsimp only [f]
    ring
  intro t s hts
  simpa only [hv] using hm hts

end Langlands.RealReductive.ParabolicPair
