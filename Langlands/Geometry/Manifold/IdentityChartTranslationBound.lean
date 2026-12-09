import Langlands.Geometry.Manifold.LieGroupPowerExpansion
import Langlands.Representation.Archimedean.HarishChandraRegularSet
import Mathlib.Analysis.Calculus.MeanValue

/-! # A mean value bound for left translation in the identity chart -/

open Function Langlands.Archimedean Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "e" => extChartAt I (1 : G)

/-- The derivative of the inverse chart followed by group inversion, translated
from the image point back to the identity by left multiplication. -/
noncomputable def identityChartInverseVelocity (x : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) I (fun y ↦ (e).symm x * ((e).symm y)⁻¹) x

private theorem contMDiffAt_identityChartInv {x : E} (hx : x ∈ (e).target) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (fun y ↦ ((e).symm y)⁻¹) x :=
  ((contMDiffOn_extChartAt_symm (I := I) (1 : G) x hx).contMDiffAt
    ((isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds hx)).inv

theorem continuousOn_identityChartInverseVelocity :
    ContinuousOn (identityChartInverseVelocity (G := G) I) (e).target := by
  let P (p : E × E) := (e).symm p.1 * ((e).symm p.2)⁻¹
  let F : E × E → E := fun p ↦ e (P p)
  let S := ((e).target ×ˢ (e).target) ∩ P ⁻¹' (e).source
  have ha := contMDiffOn_extChartAt_symm (I := I) (n := ∞) (1 : G)
  have hP : ContMDiffOn 𝓘(ℝ, E × E) I ∞ P ((e).target ×ˢ (e).target) := by
    have hfst := ha.comp (contDiff_fst.contMDiff.contMDiffOn :
      ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ Prod.fst ((e).target ×ˢ (e).target))
      (fun _ hp ↦ hp.1)
    have hsnd := ha.comp (contDiff_snd.contMDiff.contMDiffOn :
      ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ Prod.snd ((e).target ×ˢ (e).target))
      (fun _ hp ↦ hp.2)
    exact hfst.mul hsnd.inv
  have hS : IsOpen S := hP.continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target (I := I) (1 : G)).prod (isOpen_extChartAt_target (I := I) (1 : G)))
    (isOpen_extChartAt_source (I := I) (1 : G))
  have hF : ContDiffOn ℝ ∞ F S := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := (1 : G))).comp
      (hP.mono (show S ⊆ (e).target ×ˢ (e).target from inter_subset_left)) (fun _ hp ↦ by
        simpa only [extChartAt_source] using hp.2))
  have hdiag : MapsTo (fun x : E ↦ (x, x)) (e).target S :=
    fun x hx ↦ ⟨⟨hx, hx⟩, by
      change P (x, x) ∈ (e).source
      rw [show P (x, x) = 1 from mul_inv_cancel _]
      exact mem_extChartAt_source _⟩
  have hB : ContinuousOn
      (fun x : E ↦ (fderiv ℝ F (x, x)).comp (ContinuousLinearMap.inr ℝ E E)) (e).target :=
    ((hF.continuousOn_fderiv_of_isOpen hS (by simp)).comp
      (continuous_id.prodMk continuous_id).continuousOn hdiag).clm_comp continuousOn_const
  refine hB.congr fun x hx ↦ ?_
  let Q : E → G := fun y ↦ (e).symm x * ((e).symm y)⁻¹
  have hQ : MDifferentiableAt 𝓘(ℝ, E) I Q x :=
    (contMDiffAt_const.mul (contMDiffAt_identityChartInv I hx)).mdifferentiableAt (by simp)
  have hQ1 : Q x = 1 := mul_inv_cancel _
  have he : MDifferentiableAt I 𝓘(ℝ, E) e (Q x) := by
    rw [hQ1]
    exact mdifferentiableAt_extChartAt (mem_chart_source H (1 : G))
  have hv : HasFDerivAt (fun y : E ↦ (x, y)) (ContinuousLinearMap.inr ℝ E E) x :=
    (hasFDerivAt_const x x).prodMk (hasFDerivAt_id x)
  have hpartial := ((hF (x, x) (hdiag hx)).contDiffAt (hS.mem_nhds (hdiag hx))).differentiableAt
    (by simp)
  have hD := hpartial.hasFDerivAt.comp x hv
  let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e (Q x)
  have hD₁ : D = ContinuousLinearMap.id ℝ E := by
    change (mfderiv I 𝓘(ℝ, E) e (Q x) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E
    rw [hQ1, mfderiv_extChartAt_self]
    rfl
  have hchain : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ F (x, y)) x : E →L[ℝ] E) =
    D.comp (identityChartInverseVelocity (G := G) I x) :=
    mfderiv_comp x he hQ
  rw [hD₁, ContinuousLinearMap.id_comp, mfderiv_eq_fderiv] at hchain
  change fderiv ℝ (fun y ↦ F (x, y)) x = identityChartInverseVelocity (G := G) I x at hchain
  exact hchain.symm.trans hD.fderiv

private theorem fderiv_leftTranslate_inv_chart_apply {x : E} (hx : x ∈ (e).target)
    {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (g : G) (v : E) :
    fderiv ℝ (fun y ↦ f (((e).symm y)⁻¹ * g)) x v =
      groupDirectionalValue I
        (groupTangentConjugation I g⁻¹ (identityChartInverseVelocity (G := G) I x v))
        f (((e).symm x)⁻¹ * g) := by
  let Q : E → G := fun y ↦ (e).symm x * ((e).symm y)⁻¹
  let u : G → ℂ := fun z ↦ f (z * g)
  let h : G → ℂ := fun z ↦ u (((e).symm x)⁻¹ * z)
  have hQ : MDifferentiableAt 𝓘(ℝ, E) I Q x :=
    (contMDiffAt_const.mul (contMDiffAt_identityChartInv I hx)).mdifferentiableAt (by simp)
  have hh : ContMDiff I 𝓘(ℝ, ℂ) ∞ h :=
    hf.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const)
  have hc := mvfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, E)) x
    ((hh 1).mdifferentiableAt (by simp)) hQ (show Q x = 1 from mul_inv_cancel _) (v : TangentSpace 𝓘(ℝ, E) x)
  have hcomp : h ∘ Q = fun y ↦ f (((e).symm y)⁻¹ * g) := by
    funext y
    simp only [Function.comp_apply, h, u, Q, inv_mul_cancel_left]
  rw [hcomp, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hc
  change fderiv ℝ (fun y ↦ f (((e).symm y)⁻¹ * g)) x v =
    groupDirectionalValue I (identityChartInverseVelocity (G := G) I x v) u
    ((e).symm x)⁻¹ at hc
  refine hc.trans ?_
  symm
  simpa only [u, groupTangentConjugation_apply_inv] using
    groupDirectionalValue_rightTranslation I g
      (groupTangentConjugation I g⁻¹ (identityChartInverseVelocity (G := G) I x v)) hf ((e).symm x)⁻¹

variable [FiniteDimensional ℝ E]

/-- On a compact set of base points, the change in a smooth function under
small left translations is bounded by the identity chart distance times a
uniform bound on its left-invariant derivative. -/
theorem exists_identityChartBall_leftTranslate_bound {C : Set G} (hC : IsCompact C) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ {f : G → ℂ},
      ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ∀ {B : ℝ}, 0 ≤ B →
      (∀ (X : E) (x : G), ‖groupDirectionalValue I X f x‖ ≤ B * ‖X‖) →
      ∀ g ∈ C, ∀ k ∈ identityChartBall I r,
        ‖f (k⁻¹ * g) - f g‖ ≤ M * B * ‖e k - e 1‖ := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have he := (isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds (mem_extChartAt_target (I := I) (1 : G))
  obtain ⟨u, hu, hsub⟩ := Metric.mem_nhds_iff.mp he
  let r := u / 2
  have hr : 0 < r := half_pos hu
  let S := Metric.closedBall (e 1) r
  have hS : S ⊆ (e).target := (Metric.closedBall_subset_ball (half_lt_self hu)).trans hsub
  obtain ⟨L, hL⟩ := (isCompact_closedBall (e 1) r).bddAbove_image
    ((continuousOn_identityChartInverseVelocity (G := G) I).norm.mono hS)
  let Ad (g : G) : E →L[ℝ] E := groupTangentConjugation I g⁻¹
  have hAd : Continuous Ad := (continuous_tangentConjugation I).comp continuous_inv
  obtain ⟨A, hA⟩ := hC.bddAbove_image hAd.norm.continuousOn
  let M := max L 0 * max A 0
  refine ⟨r, M, hr, by dsimp [M]; positivity, ?_⟩
  intro f hf B hB hder g hg k hk
  let F : E → ℂ := fun y ↦ f (((e).symm y)⁻¹ * g)
  have hF (x : E) (hx : x ∈ S) : DifferentiableAt ℝ F x := by
    have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F x :=
      (hf.contMDiffAt).comp x ((contMDiffAt_identityChartInv I (hS hx)).mul contMDiffAt_const)
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have hnorm (x : E) (hx : x ∈ S) : ‖fderiv ℝ F x‖ ≤ M * B := by
    refine (fderiv ℝ F x).opNorm_le_bound (by dsimp [M]; positivity) fun v ↦ ?_
    let ξ := identityChartInverseVelocity (G := G) I x v
    let T := Ad g
    have hξ : ‖ξ‖ ≤ max L 0 * ‖v‖ :=
      ((identityChartInverseVelocity (G := G) I x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hL ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
    have hT : ‖T‖ ≤ max A 0 := (hA ⟨g, hg, rfl⟩).trans (le_max_left _ _)
    rw [show fderiv ℝ F x v = _ from fderiv_leftTranslate_inv_chart_apply I (hS hx) hf g v]
    calc
      ‖groupDirectionalValue I (T ξ) f (((e).symm x)⁻¹ * g)‖ ≤ B * ‖T ξ‖ := hder _ _
      _ ≤ B * (max A 0 * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left ((T.le_opNorm ξ).trans
          (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) hB
      _ ≤ B * (max A 0 * (max L 0 * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ (le_max_right _ _)) hB
      _ = M * B * ‖v‖ := by dsimp [M]; ring
  have hkS : e k ∈ S := Metric.mem_closedBall.mpr (le_of_lt (show dist (e k) (e 1) < r from hk.2))
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (hF x hx).hasFDerivAt.hasFDerivWithinAt) hnorm (convex_closedBall (e 1) r)
    (Metric.mem_closedBall_self hr.le) hkS
  simpa only [F, (e).left_inv hk.1, (e).left_inv (mem_extChartAt_source _), inv_one, one_mul] using h

end Langlands.Geometry.Manifold
