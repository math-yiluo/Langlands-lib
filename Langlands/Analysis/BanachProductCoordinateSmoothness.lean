import Langlands.Analysis.ClosedSubmoduleSmoothness
import Langlands.Analysis.ProductCoordinateScalarization
import Mathlib.Analysis.Normed.Operator.Extend

/-! Smoothness through normed product coordinates with a Banach target. -/

noncomputable section

namespace Langlands.Analysis

open Topology
open scoped ContDiff

variable {ι : Type*} {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open parameter domain, a continuous linear map to a Banach space
sends a family smooth in each normed coordinate to a smooth family. The
coordinate map induces the topology on the source of the linear map. -/
def BanachProductCoordinateSmoothnessStatement
    {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Prop :=
  ∀ (e : V →L[ℝ] ∀ i, F i), IsInducing e →
    ∀ (L : V →L[ℝ] G) (f : E → V) (s : Set E), IsOpen s →
      (∀ i, ContDiffOn ℝ ∞ (fun x => e (f x) i) s) →
      ContDiffOn ℝ ∞ (fun x => L (f x)) s

theorem contDiffOn_banach_of_product_coordinates :
    BanachProductCoordinateSmoothnessStatement
      (ι := ι) (F := F) (G := G) (V := V) (E := E) := by
  classical
  intro e he L f s hs hf
  let p := SeminormFamily.sigma
    (fun i : ι => fun _ : Unit => (normSeminorm ℝ (F i)).comp (LinearMap.proj i))
  have hp : WithSeminorms p :=
    withSeminorms_pi (fun i => norm_withSeminorms ℝ (F i))
  obtain ⟨t, K, _, hK⟩ := Seminorm.bound_comp_of_isInducing
    (p := (normSeminorm ℝ G).comp L.toLinearMap) L.continuous.norm hp
    (f := e.toLinearMap) he
  let I : Finset ι := t.image Sigma.fst
  let J : V →L[ℝ] ∀ i : I, F i.val :=
    ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i.val).comp e
  have hbound (v : V) : ‖L v‖ ≤ (K : ℝ) * ‖J v‖ := by
    refine (hK v).trans ?_
    change (K : ℝ) * ((t.sup p) (e v)) ≤ (K : ℝ) * ‖J v‖
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    apply Seminorm.finset_sup_apply_le (norm_nonneg _)
    intro j hj
    have hji : j.1 ∈ I := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    exact norm_le_pi_norm (J v) ⟨j.1, hji⟩
  let R := J.toLinearMap.range
  let S := R.topologicalClosure
  let q : V →L[ℝ] S := J.codRestrict S
    (fun v => R.le_topologicalClosure (LinearMap.mem_range_self J.toLinearMap v))
  have hq : DenseRange q := by
    change DenseRange (Set.inclusion R.le_topologicalClosure ∘ Set.rangeFactorization J)
    exact ((denseRange_inclusion_iff R.le_topologicalClosure).2 (by rfl)).comp
      Set.rangeFactorization_surjective.denseRange
      (continuous_inclusion R.le_topologicalClosure)
  let T : S →L[ℝ] G := L.toLinearMap.extendOfNorm q.toLinearMap
  have hT (v : V) : T (q v) = L v :=
    LinearMap.extendOfNorm_eq hq ⟨K, hbound⟩ v
  have hfambient : ContDiffOn ℝ ∞ (fun x => (q (f x)).val) s :=
    contDiffOn_pi.mpr fun i => hf i.val
  let A := ∀ i : I, F i.val
  let fst := ContinuousLinearMap.fst ℝ E A
  let snd := ContinuousLinearMap.snd ℝ E A
  let P := S.comap snd.toLinearMap
  let lifted (z : E × A) : P := ⟨(0, (q (f z.1)).val), (q (f z.1)).property⟩
  have hlifted : ContDiffOn ℝ ∞ lifted (Prod.fst ⁻¹' s) := by
    apply contDiffOn_infty_of_closedSubmodule
      (R.isClosed_topologicalClosure.preimage continuous_snd) (hs.preimage continuous_fst)
    exact contDiffOn_const.prodMk
      (hfambient.comp fst.contDiff.contDiffOn fun _ hz => hz)
  let project : P →L[ℝ] S :=
    (snd.comp P.subtypeL).codRestrict S fun z => z.property
  let embedParameter := ContinuousLinearMap.inl ℝ E A
  have hfclosed : ContDiffOn ℝ ∞ (fun x => q (f x)) s :=
    project.contDiff.comp_contDiffOn
      (hlifted.comp embedParameter.contDiff.contDiffOn fun _ hx => hx)
  exact (T.contDiff.comp_contDiffOn hfclosed).congr fun x _ => (hT (f x)).symm

end Langlands.Analysis
