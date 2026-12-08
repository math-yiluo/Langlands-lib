import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The differential of the group adjoint action -/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "c" => extChartAt I (1 : G)
local notation "o" => c (1 : G)

/-- Group multiplication written in the extended chart at the identity. -/
def mulInIdentityChart (p : E × E) : E := c ((c).symm p.1 * (c).symm p.2)

variable [I.Boundaryless]

private theorem contDiffAt_mulInIdentityChart :
    ContDiffAt ℝ 2 (mulInIdentityChart (G := G) I) (o, o) := by
  have h := (contMDiffAt_iff.mp ((contMDiff_mul (G := G) I ∞).contMDiffAt
    (x := ((1 : G), (1 : G))))).2
  have hfun : writtenInExtChartAt (I.prod I) I ((1 : G), 1) (fun p ↦ p.1 * p.2) =
      mulInIdentityChart (G := G) I := by
    rw [writtenInExtChartAt, extChartAt_prod, mul_one]
    rfl
  change ContDiffWithinAt ℝ ∞
    (writtenInExtChartAt (I.prod I) I ((1 : G), 1) (fun p ↦ p.1 * p.2))
    (range (I.prod I)) (extChartAt (I.prod I) ((1 : G), 1) ((1 : G), 1)) at h
  have h' : ContDiffAt ℝ ∞ (mulInIdentityChart (G := G) I) (o, o) := by
    rwa [hfun, (I.prod I).range_eq_univ, contDiffWithinAt_univ, extChartAt_prod] at h
  exact h'.of_le (by simp)

private def leftPartial (x : E) : E →L[ℝ] E :=
  (fderiv ℝ (mulInIdentityChart (G := G) I) (x, o)).comp (ContinuousLinearMap.inr ℝ E E)

private def rightPartial (x : E) : E →L[ℝ] E :=
  (fderiv ℝ (mulInIdentityChart (G := G) I) (o, x)).comp (ContinuousLinearMap.inl ℝ E E)

private theorem smooth_leftPartial : ContDiffAt ℝ 1 (leftPartial (G := G) I) o := by
  have h := (contDiffAt_mulInIdentityChart (G := G) I).fderiv_right (m := 1) le_rfl
  have hline : ContDiffAt ℝ 1 (fun x : E ↦ (x, o)) o :=
    contDiffAt_id.prodMk contDiffAt_const
  have hpartial : ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ (mulInIdentityChart (G := G) I) (x, o)) o :=
    h.comp (g := fderiv ℝ (mulInIdentityChart (G := G) I)) (f := fun x ↦ (x, o)) o hline
  exact ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
    (ContinuousLinearMap.inr ℝ E E)).contDiff.contDiffAt.comp o hpartial

private theorem smooth_rightPartial : ContDiffAt ℝ 1 (rightPartial (G := G) I) o := by
  have h := (contDiffAt_mulInIdentityChart (G := G) I).fderiv_right (m := 1) le_rfl
  have hline : ContDiffAt ℝ 1 (fun x : E ↦ (o, x)) o :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
    (ContinuousLinearMap.inl ℝ E E)).contDiff.contDiffAt.comp o (h.comp o hline)

omit [LieGroup I ∞ G] [I.Boundaryless] in
private theorem chart_symm_at_one : (c).symm o = (1 : G) :=
  (c).left_inv (mem_extChartAt_source (I := I) (1 : G))

private theorem hasMFDerivAt_chart_symm : HasMFDerivAt 𝓘(ℝ, E) I (c).symm o
    (ContinuousLinearMap.id ℝ E) := by
  have h := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := (1 : ℕ∞ω)) (1 : G)
  rw [I.range_eq_univ, contMDiffWithinAt_univ] at h
  have hd := (h.mdifferentiableAt (by simp)).hasMFDerivAt
  rwa [← mfderivWithin_univ, ← I.range_eq_univ, mfderivWithin_range_extChartAt_symm] at hd

private theorem leftPartial_eq {g : G} (hg : g ∈ (c).source)
    (hd : DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (c g, o)) :
    leftPartial (G := G) I (c g) =
      (mfderiv I 𝓘(ℝ, E) c g).comp (mfderiv I I (fun h : G ↦ g * h) 1) := by
  have hslice : HasFDerivAt (fun y : E ↦ (c g, y)) (ContinuousLinearMap.inr ℝ E E) o :=
    (hasFDerivAt_const (c g) o).prodMk (hasFDerivAt_id o)
  have hf := hd.hasFDerivAt.comp o hslice
  have hc : MDifferentiableAt I 𝓘(ℝ, E) c (g * (c).symm o) := by
    rw [chart_symm_at_one, mul_one]
    exact mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hg)
  have hg' : MDifferentiableAt I I (fun h : G ↦ g * h) ((c).symm o) := mdifferentiableAt_mul_left
  have h := hg'.hasMFDerivAt.comp o (hasMFDerivAt_chart_symm (G := G) I)
  have h' : HasFDerivAt (c ∘ ((fun h : G ↦ g * h) ∘ (c).symm))
      ((mfderiv I 𝓘(ℝ, E) c (g * (c).symm o) : E →L[ℝ] E).comp
        ((mfderiv I I (fun h : G ↦ g * h) ((c).symm o) : E →L[ℝ] E).comp
          (ContinuousLinearMap.id ℝ E))) o :=
    (hc.hasMFDerivAt.comp o h).hasFDerivAt
  have hfun : c ∘ ((fun h : G ↦ g * h) ∘ (c).symm) =
      mulInIdentityChart (G := G) I ∘ (fun y : E ↦ (c g, y)) := by
    funext y
    change c (g * (c).symm y) = c ((c).symm (c g) * (c).symm y)
    rw [(c).left_inv hg]
  rw [hfun, chart_symm_at_one, mul_one, ContinuousLinearMap.comp_id] at h'
  exact hf.unique h'

private theorem rightPartial_eq {g : G} (hg : g ∈ (c).source)
    (hd : DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (o, c g)) :
    rightPartial (G := G) I (c g) =
      (mfderiv I 𝓘(ℝ, E) c g).comp (mfderiv I I (fun h : G ↦ h * g) 1) := by
  have hslice : HasFDerivAt (fun y : E ↦ (y, c g)) (ContinuousLinearMap.inl ℝ E E) o :=
    (hasFDerivAt_id o).prodMk (hasFDerivAt_const (c g) o)
  have hf := hd.hasFDerivAt.comp o hslice
  have hc : MDifferentiableAt I 𝓘(ℝ, E) c ((c).symm o * g) := by
    rw [chart_symm_at_one, one_mul]
    exact mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hg)
  have hg' : MDifferentiableAt I I (fun h : G ↦ h * g) ((c).symm o) := mdifferentiableAt_mul_right
  have h := hg'.hasMFDerivAt.comp o (hasMFDerivAt_chart_symm (G := G) I)
  have h' : HasFDerivAt (c ∘ ((fun h : G ↦ h * g) ∘ (c).symm))
      ((mfderiv I 𝓘(ℝ, E) c ((c).symm o * g) : E →L[ℝ] E).comp
        ((mfderiv I I (fun h : G ↦ h * g) ((c).symm o) : E →L[ℝ] E).comp
          (ContinuousLinearMap.id ℝ E))) o :=
    (hc.hasMFDerivAt.comp o h).hasFDerivAt
  have hfun : c ∘ ((fun h : G ↦ h * g) ∘ (c).symm) =
      mulInIdentityChart (G := G) I ∘ (fun y : E ↦ (y, c g)) := by
    funext y
    change c ((c).symm y * g) = c ((c).symm y * (c).symm (c g))
    rw [(c).left_inv hg]
  rw [hfun, chart_symm_at_one, one_mul, ContinuousLinearMap.comp_id] at h'
  exact hf.unique h'

private theorem leftPartial_at_one : leftPartial (G := G) I o = 1 := by
  have hd := (contDiffAt_mulInIdentityChart (G := G) I).differentiableAt two_ne_zero
  rw [leftPartial_eq I (mem_extChartAt_source (I := I) (1 : G)) hd,
    show (fun h : G ↦ 1 * h) = id from funext one_mul, mfderiv_id,
    mfderiv_extChartAt_self, ContinuousLinearMap.comp_id]
  rfl

private theorem rightPartial_at_one : rightPartial (G := G) I o = 1 := by
  have hd := (contDiffAt_mulInIdentityChart (G := G) I).differentiableAt two_ne_zero
  rw [rightPartial_eq I (mem_extChartAt_source (I := I) (1 : G)) hd,
    show (fun h : G ↦ h * 1) = id from funext mul_one, mfderiv_id,
    mfderiv_extChartAt_self, ContinuousLinearMap.comp_id]
  rfl

private theorem eventually_differentiableAt_partials :
    ∀ᶠ x in 𝓝 o, DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (x, o) ∧
      DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (o, x) := by
  have hdiff := (contDiffAt_mulInIdentityChart (G := G) I).eventually (by simp)
  have hl : ContinuousAt (fun x : E ↦ (x, o)) o := continuousAt_id.prodMk continuousAt_const
  have hr : ContinuousAt (fun x : E ↦ (o, x)) o := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hl.tendsto.eventually hdiff, hr.tendsto.eventually hdiff] with x hx hx'
  exact ⟨hx.differentiableAt two_ne_zero, hx'.differentiableAt two_ne_zero⟩

private theorem rightPartial_comp_adjoint {g : G} (hg : g ∈ (c).source)
    (hl : DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (c g, o))
    (hr : DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (o, c g)) :
    (rightPartial (G := G) I (c g)).comp (groupTangentConjugation I g) =
      leftPartial (G := G) I (c g) := by
  have hconj1 : g * (1 : G) * g⁻¹ = 1 := by simp
  have hcomp : (fun h : G ↦ h * g) ∘ (fun h : G ↦ g * h * g⁻¹) = (fun h : G ↦ g * h) := by
    funext h
    simp [mul_assoc]
  have hR : MDifferentiableAt I I (fun h : G ↦ h * g) (g * (1 : G) * g⁻¹) :=
    mdifferentiableAt_mul_right
  have h := mfderiv_comp (1 : G) hR (mdifferentiableAt_conjugation I g 1)
  rw [hcomp, hconj1] at h
  rw [rightPartial_eq I hg hr, leftPartial_eq I hg hl, h]
  rfl

private theorem leftPartial_apply_eventuallyEq_pullback [CompleteSpace E] (Y : GroupLieAlgebra I G) :
    (fun x : E ↦ leftPartial (G := G) I x Y) =ᶠ[𝓝 o]
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (c).symm (mulInvariantVectorField Y) (range I) := by
  filter_upwards [extChartAt_target_mem_nhds (I := I) (1 : G),
    eventually_differentiableAt_partials (G := G) I] with x hx hd
  have hsrc := (c).map_target hx
  have hchart := (c).right_inv hx
  have hleft := leftPartial_eq I hsrc (show DifferentiableAt ℝ (mulInIdentityChart (G := G) I)
    (c ((c).symm x), o) by rw [hchart]; exact hd.1)
  rw [hchart] at hleft
  rw [hleft, VectorField.mpullbackWithin_apply]
  let D := mfderiv I 𝓘(ℝ, E) c ((c).symm x)
  let J := mfderivWithin 𝓘(ℝ, E) I (c).symm (range I) x
  let V := mulInvariantVectorField Y ((c).symm x)
  change D V = J.inverse V
  have hcomp : J.comp D = ContinuousLinearMap.id ℝ E :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) hx
  have hJ := isInvertible_mfderivWithin_extChartAt_symm (I := I) hx
  calc
    D V = J.inverse (J (D V)) := (congrArg (fun T => T (D V)) hJ.inverse_comp_self).symm
    _ = J.inverse V := congrArg J.inverse (congrArg (fun T => T V) hcomp)

private theorem fderiv_leftPartial_apply (X Y : E) :
    fderiv ℝ (leftPartial (G := G) I) o X Y =
      fderiv ℝ (fderiv ℝ (mulInIdentityChart (G := G) I)) (o, o) (X, 0) (0, Y) := by
  have h := (contDiffAt_mulInIdentityChart (G := G) I).fderiv_right (m := 1) le_rfl
  have hline : HasFDerivAt (fun x : E ↦ (x, o)) (ContinuousLinearMap.inl ℝ E E) o :=
    hasFDerivAt_prodMk_left o o
  have hd := ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
    (ContinuousLinearMap.inr ℝ E E)).hasFDerivAt.comp o
      ((h.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun x ↦ (x, o)) o hline)
  exact congrArg (fun T : E →L[ℝ] E →L[ℝ] E ↦ T X Y) hd.fderiv

private theorem fderiv_rightPartial_apply (X Y : E) :
    fderiv ℝ (rightPartial (G := G) I) o X Y =
      fderiv ℝ (fderiv ℝ (mulInIdentityChart (G := G) I)) (o, o) (0, X) (Y, 0) := by
  have h := (contDiffAt_mulInIdentityChart (G := G) I).fderiv_right (m := 1) le_rfl
  have hline : HasFDerivAt (fun x : E ↦ (o, x)) (ContinuousLinearMap.inr ℝ E E) o :=
    hasFDerivAt_prodMk_right o o
  have hd := ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
    (ContinuousLinearMap.inl ℝ E E)).hasFDerivAt.comp o
      ((h.differentiableAt one_ne_zero).hasFDerivAt.comp o hline)
  exact congrArg (fun T : E →L[ℝ] E →L[ℝ] E ↦ T X Y) hd.fderiv

private theorem bracket_eq_fderiv_leftPartial [CompleteSpace E] (X Y : GroupLieAlgebra I G) :
    ⁅X, Y⁆ = fderiv ℝ (leftPartial (G := G) I) o X Y -
      fderiv ℝ (leftPartial (G := G) I) o Y X := by
  rw [GroupLieAlgebra.bracket_def, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_apply, mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id]
  have hs : (c).symm ⁻¹' (univ : Set G) ∩ range I = (univ : Set E) := by
    simp [I.range_eq_univ]
  rw [hs, VectorField.lieBracketWithin_univ]
  change VectorField.lieBracket ℝ
    (VectorField.mpullbackWithin 𝓘(ℝ, E) I (c).symm (mulInvariantVectorField X) (range I))
    (VectorField.mpullbackWithin 𝓘(ℝ, E) I (c).symm (mulInvariantVectorField Y) (range I)) o = _
  rw [VectorField.lieBracket]
  have hX := leftPartial_apply_eventuallyEq_pullback I X
  have hY := leftPartial_apply_eventuallyEq_pullback I Y
  rw [← hX.fderiv_eq, ← hY.fderiv_eq, ← hX.eq_of_nhds, ← hY.eq_of_nhds]
  have heval (Z : E) : fderiv ℝ (fun x : E ↦ leftPartial (G := G) I x Z) o =
      (ContinuousLinearMap.apply ℝ E Z).comp (fderiv ℝ (leftPartial (G := G) I) o) := by
    exact ((ContinuousLinearMap.apply ℝ E Z).hasFDerivAt.comp o
      ((smooth_leftPartial (G := G) I).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [heval X, heval Y]
  change fderiv ℝ (leftPartial (G := G) I) o (leftPartial (G := G) I o X) Y -
      fderiv ℝ (leftPartial (G := G) I) o (leftPartial (G := G) I o Y) X = _
  rw [leftPartial_at_one]
  rfl

/-- The continuous linear form of the Lie algebra adjoint action. In the identity
chart it is obtained by subtracting the derivatives of the two partial derivatives of
group multiplication. -/
def continuousLieAdjoint : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (leftPartial (G := G) I) o - fderiv ℝ (rightPartial (G := G) I) o

/-- The operator `continuousLieAdjoint` acts by the Lie algebra bracket. -/
theorem continuousLieAdjoint_apply [CompleteSpace E] (X Y : GroupLieAlgebra I G) :
    continuousLieAdjoint (G := G) I X Y = ⁅X, Y⁆ := by
  rw [bracket_eq_fderiv_leftPartial]
  change fderiv ℝ (leftPartial (G := G) I) o X Y - fderiv ℝ (rightPartial (G := G) I) o X Y = _
  rw [fderiv_rightPartial_apply, fderiv_leftPartial_apply I Y X]
  have h := (contDiffAt_mulInIdentityChart (G := G) I).isSymmSndFDerivAt (by simp)
  rw [h (0, X) (Y, 0)]

/-- The derivative of the group adjoint action at the identity, in the extended chart
and in the norm of continuous linear maps. -/
theorem hasFDerivAt_groupTangentConjugation_in_chart [CompleteSpace E] :
    HasFDerivAt (fun x : E ↦ (show E →L[ℝ] E from groupTangentConjugation I ((c).symm x)))
      (continuousLieAdjoint (G := G) I) o := by
  let L := leftPartial (G := G) I
  let R := rightPartial (G := G) I
  let F : E → E →L[ℝ] E := fun x ↦ Ring.inverse (R x) * L x
  have hL : DifferentiableAt ℝ L o := (smooth_leftPartial (G := G) I).differentiableAt one_ne_zero
  have hR : DifferentiableAt ℝ R o := (smooth_rightPartial (G := G) I).differentiableAt one_ne_zero
  have hL0 : L o = 1 := leftPartial_at_one I
  have hR0 : R o = 1 := rightPartial_at_one I
  have hF0 : F o = 1 := by
    change Ring.inverse (R o) * L o = 1
    rw [hR0, hL0]
    simp
  have hinv : DifferentiableAt ℝ (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (R o) := by
    rw [hR0]
    exact (contDiffAt_ringInverse ℝ (n := 1) (1 : (E →L[ℝ] E)ˣ)).differentiableAt one_ne_zero
  have hF : DifferentiableAt ℝ F o := (hinv.comp o hR).mul hL
  have hunit : ∀ᶠ x in 𝓝 o, IsUnit (R x) :=
    hR.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds (hR0 ▸ isUnit_one))
  have hprod : (fun x ↦ R x * F x) =ᶠ[𝓝 o] L :=
    hunit.mono fun x hx ↦ Ring.mul_inverse_cancel_left (R x) (L x) hx
  have hprodDeriv : HasFDerivAt (fun x ↦ R x * F x)
      (fderiv ℝ R o + fderiv ℝ F o) o := by
    have h := hR.hasFDerivAt.mul' hF.hasFDerivAt
    rw [hR0, hF0] at h
    convert h using 1
    apply ContinuousLinearMap.ext
    intro Z
    change fderiv ℝ R o Z + fderiv ℝ F o Z =
      1 * fderiv ℝ F o Z + fderiv ℝ R o Z * 1
    rw [one_mul, mul_one, add_comm]
  have hDeriv : fderiv ℝ F o = continuousLieAdjoint (G := G) I := by
    have heq := (hprodDeriv.congr_of_eventuallyEq hprod.symm).fderiv
    change fderiv ℝ F o = fderiv ℝ L o - fderiv ℝ R o
    rw [heq, add_sub_cancel_left]
  rw [← hDeriv]
  refine hF.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_target_mem_nhds (I := I) (1 : G),
    eventually_differentiableAt_partials (G := G) I, hunit] with x hx hd hu
  have hsrc := (c).map_target hx
  have hchart := (c).right_inv hx
  have hcomp := rightPartial_comp_adjoint I hsrc
    (show DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (c ((c).symm x), o)
      by rw [hchart]; exact hd.1)
    (show DifferentiableAt ℝ (mulInIdentityChart (G := G) I) (o, c ((c).symm x))
      by rw [hchart]; exact hd.2)
  rw [hchart] at hcomp
  let A : E →L[ℝ] E := groupTangentConjugation I ((c).symm x)
  change R x * A = L x at hcomp
  change A = Ring.inverse (R x) * L x
  rw [← hcomp, Ring.inverse_mul_cancel_left _ _ hu]

/-- Along a curve through the identity with initial velocity `X`, the adjoint
action has derivative `continuousLieAdjoint I X`. -/
theorem hasDerivAt_groupTangentConjugation [CompleteSpace E] {γ : ℝ → G}
    {X : GroupLieAlgebra I G} (h0 : γ 0 = 1) (hγ : ContinuousAt γ 0)
    (hchart : HasDerivAt (c ∘ γ) X 0) :
    HasDerivAt (fun t ↦ (show E →L[ℝ] E from groupTangentConjugation I (γ t)))
      (continuousLieAdjoint (G := G) I X) 0 := by
  have hadj : HasFDerivAt
      (fun x : E ↦ (show E →L[ℝ] E from groupTangentConjugation I ((c).symm x)))
      (continuousLieAdjoint (G := G) I) (c (γ 0)) := by
    rw [h0]
    exact hasFDerivAt_groupTangentConjugation_in_chart (G := G) I
  have hsrc : (c).source ∈ 𝓝 (γ 0) := by
    rw [h0]
    exact extChartAt_source_mem_nhds (I := I) (1 : G)
  refine (hadj.comp_hasDerivAt 0 hchart).congr_of_eventuallyEq ?_
  filter_upwards [hγ.preimage_mem_nhds hsrc] with t ht
  change groupTangentConjugation I (γ t) = groupTangentConjugation I ((c).symm (c (γ t)))
  rw [(c).left_inv ht]

end Langlands.Geometry.Manifold
