import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Products of two closed subgroups of a linear Lie group

Let `G`, `P`, `K` be closed subgroups of the units of a finite-dimensional normed real algebra `𝔸`
with `P, K ≤ G` and `P K = G`. Then the Lie algebras satisfy `𝔤 = 𝔭 ⊔ 𝔨`
(`lieSubmodule_eq_sup_of_forall_mul`), and the multiplication `P × K → G` has smooth local
sections (`exists_local_mul_sections`). Near every point of `G`, the two factors of a
factorization `g = q k` can be chosen as smooth functions of `g ∈ 𝔸`.

The Lie algebra equality follows from two Hausdorff-dimension bounds. The group `G` is covered
by the images of countably many smooth maps `(X, Y) ↦ q exp X exp Y k` whose domains have dimension
at most `dim (𝔭 ⊔ 𝔨)`. The local exponential chart gives a lower bound of `dim 𝔤`. For the local
sections, `IsExpLieAlgebra.exists_exp_mul_exp` uses the inverse function theorem. If the Lie
algebra `𝔥` of a closed subgroup `H` is the direct sum of `𝔞` and `𝔟`, every element of `H` near
`1` is `exp A exp B` with `A ∈ 𝔞` and `B ∈ 𝔟` depending smoothly on that element.
-/

noncomputable section

namespace Langlands.LinearLieGroup

open scoped ContDiff Topology ENNReal
open NormedSpace Set Filter Module

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]

local notation "𝔢" => expPartialHomeomorph 𝔸

section TwoFactor

variable (𝔞 𝔟 𝔠 : Submodule ℝ 𝔸)

/-- The map `(a, b, c) ↦ log (exp a · exp b) + c` on `𝔞 × 𝔟 × 𝔠`, with the local logarithm
`(expPartialHomeomorph 𝔸).symm`. -/
def expMulExpLog (v : 𝔞 × 𝔟 × 𝔠) : 𝔸 :=
  (𝔢).symm (exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸)) + (v.2.2 : 𝔸)

/-- The linear map `(a, b, c) ↦ a + b + c` from `𝔞 × 𝔟 × 𝔠` to `𝔸`. -/
def sumMap : 𝔞 × 𝔟 × 𝔠 →L[ℝ] 𝔸 :=
  𝔞.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔞 (𝔟 × 𝔠)) +
    𝔟.subtypeL.comp ((ContinuousLinearMap.fst ℝ 𝔟 𝔠).comp (ContinuousLinearMap.snd ℝ 𝔞 (𝔟 × 𝔠))) +
    𝔠.subtypeL.comp ((ContinuousLinearMap.snd ℝ 𝔟 𝔠).comp (ContinuousLinearMap.snd ℝ 𝔞 (𝔟 × 𝔠)))

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
@[simp] theorem sumMap_apply (v : 𝔞 × 𝔟 × 𝔠) :
    sumMap 𝔞 𝔟 𝔠 v = (v.1 : 𝔸) + (v.2.1 : 𝔸) + (v.2.2 : 𝔸) := rfl

omit [FiniteDimensional ℝ 𝔸] in
/-- `(a, b) ↦ exp a · exp b` is smooth on `𝔞 × 𝔟 × 𝔠`. -/
theorem contDiff_expMulExp :
    ContDiff ℝ ∞ (fun v : 𝔞 × 𝔟 × 𝔠 => exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸)) :=
  ((contDiff_exp 𝔸).comp (𝔞.subtypeL.contDiff.comp contDiff_fst)).mul
    ((contDiff_exp 𝔸).comp (𝔟.subtypeL.contDiff.comp (contDiff_fst.comp contDiff_snd)))

omit [FiniteDimensional ℝ 𝔸] in
/-- `expMulExpLog` is smooth where `exp a · exp b` lies in the domain of the local logarithm. -/
theorem contDiffOn_expMulExpLog :
    ContDiffOn ℝ ∞ (expMulExpLog 𝔞 𝔟 𝔠)
      {v | exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸) ∈ (𝔢).target} :=
  ((contDiffOn_expPartialHomeomorph_symm 𝔸).comp (contDiff_expMulExp 𝔞 𝔟 𝔠).contDiffOn
    (fun _ hv => hv)).add
    (𝔠.subtypeL.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn

omit [FiniteDimensional ℝ 𝔸] in
/-- The derivative of `expMulExpLog` at `0` is `(a, b, c) ↦ a + b + c`. -/
theorem hasFDerivAt_expMulExpLog_zero :
    HasFDerivAt (expMulExpLog 𝔞 𝔟 𝔠) (sumMap 𝔞 𝔟 𝔠) 0 := by
  set A : 𝔞 × 𝔟 × 𝔠 →L[ℝ] 𝔸 := 𝔞.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔞 (𝔟 × 𝔠))
  set B : 𝔞 × 𝔟 × 𝔠 →L[ℝ] 𝔸 :=
    𝔟.subtypeL.comp ((ContinuousLinearMap.fst ℝ 𝔟 𝔠).comp (ContinuousLinearMap.snd ℝ 𝔞 (𝔟 × 𝔠)))
  set C : 𝔞 × 𝔟 × 𝔠 →L[ℝ] 𝔸 :=
    𝔠.subtypeL.comp ((ContinuousLinearMap.snd ℝ 𝔟 𝔠).comp (ContinuousLinearMap.snd ℝ 𝔞 (𝔟 × 𝔠)))
  have hE : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) 0 := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
  have hA : HasFDerivAt (fun v : 𝔞 × 𝔟 × 𝔠 => exp (v.1 : 𝔸)) A 0 := by
    have hA0 : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (A 0) := by rw [map_zero]; exact hE
    exact (hA0.comp (0 : 𝔞 × 𝔟 × 𝔠) A.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [A])
  have hB : HasFDerivAt (fun v : 𝔞 × 𝔟 × 𝔠 => exp (v.2.1 : 𝔸)) B 0 := by
    have hB0 : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (B 0) := by rw [map_zero]; exact hE
    exact (hB0.comp (0 : 𝔞 × 𝔟 × 𝔠) B.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [B])
  have hAB : HasFDerivAt (fun v : 𝔞 × 𝔟 × 𝔠 => exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸)) (A + B) 0 := by
    refine (hA.mul' hB).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [A, B, exp_zero]
    exact add_comm _ _
  have hL : HasFDerivAt (𝔢).symm (1 : 𝔸 →L[ℝ] 𝔸)
      (exp ((0 : 𝔞 × 𝔟 × 𝔠).1 : 𝔸) * exp ((0 : 𝔞 × 𝔟 × 𝔠).2.1 : 𝔸)) := by
    simpa using hasFDerivAt_expSymm_one (𝔸 := 𝔸)
  have hLAB := hL.comp (0 : 𝔞 × 𝔟 × 𝔠) hAB
  have hsum := hLAB.add C.hasFDerivAt
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [A, B, C, sumMap]

end TwoFactor

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
/-- Under the decomposition `𝔥 = 𝔞 ⊕ 𝔟` and a complement `𝔠` of `𝔥`, the map
`(a, b, c) ↦ a + b + c` is bijective. -/
theorem bijective_sumMap {𝔥 𝔞 𝔟 𝔠 : Submodule ℝ 𝔸} (h𝔞 : 𝔞 ≤ 𝔥) (h𝔟 : 𝔟 ≤ 𝔥)
    (hsup : 𝔥 ≤ 𝔞 ⊔ 𝔟) (hdisj : Disjoint 𝔞 𝔟) (h𝔠 : IsCompl 𝔥 𝔠) :
    Function.Bijective (sumMap 𝔞 𝔟 𝔠) := by
  constructor
  · intro v w hvw
    rw [sumMap_apply, sumMap_apply] at hvw
    have hc : (v.2.2 : 𝔸) - w.2.2 = -(((v.1 : 𝔸) - w.1) + ((v.2.1 : 𝔸) - w.2.1)) := by
      rw [← sub_eq_zero]
      have : (v.1 : 𝔸) + v.2.1 + v.2.2 - (w.1 + w.2.1 + w.2.2) = 0 := sub_eq_zero.2 hvw
      rw [← this]; abel
    have hc0 : (v.2.2 : 𝔸) - w.2.2 = 0 := by
      refine (Submodule.disjoint_def.1 h𝔠.disjoint) _ ?_ (𝔠.sub_mem v.2.2.2 w.2.2.2)
      rw [hc]
      exact 𝔥.neg_mem (𝔥.add_mem (h𝔞 (𝔞.sub_mem v.1.2 w.1.2)) (h𝔟 (𝔟.sub_mem v.2.1.2 w.2.1.2)))
    have ha : (v.1 : 𝔸) - w.1 = -((v.2.1 : 𝔸) - w.2.1) := by
      rw [← sub_eq_zero]
      have : (v.1 : 𝔸) + v.2.1 + v.2.2 - (w.1 + w.2.1 + w.2.2) = 0 := sub_eq_zero.2 hvw
      rw [← this, ← sub_eq_zero.1 hc0]; abel
    have ha0 : (v.1 : 𝔸) - w.1 = 0 := by
      refine (Submodule.disjoint_def.1 hdisj) _ (𝔞.sub_mem v.1.2 w.1.2) ?_
      rw [ha]
      exact 𝔟.neg_mem (𝔟.sub_mem v.2.1.2 w.2.1.2)
    have hb0 : (v.2.1 : 𝔸) - w.2.1 = 0 := by
      rw [ha0, zero_eq_neg] at ha
      exact ha
    refine Prod.ext (Subtype.ext (sub_eq_zero.1 ha0)) (Prod.ext (Subtype.ext (sub_eq_zero.1 hb0))
      (Subtype.ext (sub_eq_zero.1 hc0)))
  · intro x
    have hx : x ∈ 𝔥 ⊔ 𝔠 := by rw [h𝔠.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), rfl⟩

namespace IsExpLieAlgebra

/-- **Two-factor exponential coordinates.** Let `H` be a subgroup of `𝔸ˣ` with exponential Lie
algebra `𝔥`, and let `𝔥` be the direct sum of subspaces `𝔞` and `𝔟`. There are an open
neighbourhood `O` of `1` in `𝔸` and smooth maps `α`, `β` on `O` with values in `𝔞` and `𝔟` such that
every `y ∈ H` with `y ∈ O` is `exp (α y) · exp (β y)`. -/
theorem exists_exp_mul_exp {H : Subgroup 𝔸ˣ} {𝔥 : Submodule ℝ 𝔸} (hH : IsExpLieAlgebra H 𝔥)
    {𝔞 𝔟 : Submodule ℝ 𝔸} (h𝔞 : 𝔞 ≤ 𝔥) (h𝔟 : 𝔟 ≤ 𝔥) (hsup : 𝔥 ≤ 𝔞 ⊔ 𝔟)
    (hdisj : Disjoint 𝔞 𝔟) :
    ∃ (O : Set 𝔸) (α β : 𝔸 → 𝔸), IsOpen O ∧ (1 : 𝔸) ∈ O ∧
      ContDiffOn ℝ ∞ α O ∧ ContDiffOn ℝ ∞ β O ∧ (∀ x, α x ∈ 𝔞 ∧ β x ∈ 𝔟) ∧
      ∀ y ∈ H, ((y : 𝔸ˣ) : 𝔸) ∈ O → exp (α y) * exp (β y) = y := by
  obtain ⟨𝔠, h𝔠⟩ := Submodule.exists_isCompl 𝔥
  set Φ := expMulExpLog 𝔞 𝔟 𝔠 with hΦdef
  have hbij := bijective_sumMap h𝔞 h𝔟 hsup hdisj h𝔠
  let e : (𝔞 × 𝔟 × 𝔠) ≃L[ℝ] 𝔸 :=
    (LinearEquiv.ofBijective (sumMap 𝔞 𝔟 𝔠 : (𝔞 × 𝔟 × 𝔠) →ₗ[ℝ] 𝔸) hbij).toContinuousLinearEquiv
  have he : ∀ v, e v = sumMap 𝔞 𝔟 𝔠 v := fun _ => rfl
  set Ψ : 𝔸 → 𝔸 := fun x => Φ (e.symm x) with hΨdef
  set U : Set 𝔸 := {x | exp ((e.symm x).1 : 𝔸) * exp ((e.symm x).2.1 : 𝔸) ∈ (𝔢).target}
    with hUdef
  have hU : IsOpen U :=
    (𝔢).open_target.preimage ((contDiff_expMulExp 𝔞 𝔟 𝔠).continuous.comp e.symm.continuous)
  have hΨU : ContDiffOn ℝ ∞ Ψ U :=
    (contDiffOn_expMulExpLog 𝔞 𝔟 𝔠).comp e.symm.contDiff.contDiffOn (fun _ hx => hx)
  have hesymm0 : e.symm 0 = 0 := map_zero _
  have h0U : (0 : 𝔸) ∈ U := by
    show exp ((e.symm 0).1 : 𝔸) * exp ((e.symm 0).2.1 : 𝔸) ∈ (𝔢).target
    rw [hesymm0]
    simpa using one_mem_expPartialHomeomorph_target 𝔸
  have hΨ0 : Ψ 0 = 0 := by
    simp [hΨdef, hesymm0, hΦdef, expMulExpLog, expPartialHomeomorph_symm_one]
  have hΨd : HasFDerivAt Ψ
      ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
    have h1 := hasFDerivAt_expMulExpLog_zero 𝔞 𝔟 𝔠
    rw [← hesymm0] at h1
    refine (h1.comp (0 : 𝔸) e.symm.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
    rw [← he, e.apply_symm_apply]
    rfl
  have hΨc : ContDiffAt ℝ ∞ Ψ 0 := hΨU.contDiffAt (hU.mem_nhds h0U)
  let F₀ := hΨc.toOpenPartialHomeomorph Ψ hΨd (by simp)
  have hcont : ContinuousOn (fderiv ℝ Ψ) U := hΨU.continuousOn_fderiv_of_isOpen hU (by simp)
  have hS₁ : IsOpen (U ∩ fderiv ℝ Ψ ⁻¹' {u | IsUnit u}) :=
    hcont.isOpen_inter_preimage hU Units.isOpen
  have hN : IsOpen {x : 𝔸 | exp ((e.symm x).1 : 𝔸) * exp ((e.symm x).2.1 : 𝔸) ∈ hH.nhdOne} :=
    hH.isOpen_nhdOne.preimage ((contDiff_expMulExp 𝔞 𝔟 𝔠).continuous.comp e.symm.continuous)
  set S₂ := (U ∩ fderiv ℝ Ψ ⁻¹' {u | IsUnit u}) ∩
    {x : 𝔸 | exp ((e.symm x).1 : 𝔸) * exp ((e.symm x).2.1 : 𝔸) ∈ hH.nhdOne} with hS₂def
  have hS₂ : IsOpen S₂ := hS₁.inter hN
  let F := F₀.restrOpen S₂ hS₂
  have hF : (F : 𝔸 → 𝔸) = Ψ := rfl
  have h0F : (0 : 𝔸) ∈ F.source := by
    refine ⟨hΨc.mem_toOpenPartialHomeomorph_source _ _, ⟨⟨h0U, ?_⟩, ?_⟩⟩
    · show IsUnit (fderiv ℝ Ψ 0)
      rw [hΨd.fderiv]
      exact isUnit_one
    · show exp ((e.symm 0).1 : 𝔸) * exp ((e.symm 0).2.1 : 𝔸) ∈ hH.nhdOne
      rw [hesymm0]
      simpa using hH.one_mem_nhdOne
  have h0T : (0 : 𝔸) ∈ F.target := by
    have := F.map_source h0F
    rwa [hF, hΨ0] at this
  have hFsymm : ContDiffOn ℝ ∞ F.symm F.target := by
    intro w hw
    apply ContDiffAt.contDiffWithinAt
    have hz : F.symm w ∈ F.source := F.map_target hw
    have hzS : F.symm w ∈ S₂ := hz.2
    have hu : IsUnit (fderiv ℝ Ψ (F.symm w)) := hzS.1.2
    have hΨz : ContDiffAt ℝ ∞ Ψ (F.symm w) := hΨU.contDiffAt (hU.mem_nhds hzS.1.1)
    have hdiff : HasFDerivAt Ψ (fderiv ℝ Ψ (F.symm w)) (F.symm w) :=
      (hΨz.differentiableAt (by simp)).hasFDerivAt
    have key : ((ContinuousLinearEquiv.unitsEquiv ℝ 𝔸 hu.unit : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) =
        fderiv ℝ Ψ (F.symm w) := by
      ext x; simp
    exact F.contDiffAt_symm hw (key ▸ hdiff) hΨz
  -- The open set and the two factors.
  set O : Set 𝔸 := hH.nhdOne ∩ (𝔢).symm ⁻¹' F.target with hOdef
  have hO : IsOpen O :=
    ((𝔢).continuousOn_symm.mono hH.nhdOne_subset_target).isOpen_inter_preimage hH.isOpen_nhdOne
      F.open_target
  have h1O : (1 : 𝔸) ∈ O := ⟨hH.one_mem_nhdOne, by
    show (𝔢).symm 1 ∈ F.target
    rw [expPartialHomeomorph_symm_one]; exact h0T⟩
  have hLO : ContDiffOn ℝ ∞ (fun x => F.symm ((𝔢).symm x)) O :=
    hFsymm.comp ((contDiffOn_expPartialHomeomorph_symm 𝔸).mono
      (fun x hx => hH.nhdOne_subset_target hx.1)) (fun x hx => hx.2)
  refine ⟨O, fun x => ((e.symm (F.symm ((𝔢).symm x))).1 : 𝔸),
    fun x => ((e.symm (F.symm ((𝔢).symm x))).2.1 : 𝔸), hO, h1O, ?_, ?_,
    fun x => ⟨(e.symm (F.symm ((𝔢).symm x))).1.2, (e.symm (F.symm ((𝔢).symm x))).2.1.2⟩, ?_⟩
  · exact (𝔞.subtypeL.contDiff.comp (contDiff_fst.comp e.symm.contDiff)).comp_contDiffOn hLO
  · exact (𝔟.subtypeL.contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp e.symm.contDiff))).comp_contDiffOn hLO
  · intro y hy hyO
    set X := (𝔢).symm ((y : 𝔸ˣ) : 𝔸) with hXdef
    set w := F.symm X with hwdef
    set v := e.symm w with hvdef
    have hwS : w ∈ S₂ := (F.map_target hyO.2).2
    have hvN : exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸) ∈ hH.nhdOne := hwS.2
    have hFw : Ψ w = X := F.right_inv hyO.2
    have hΦv : (𝔢).symm (exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸)) + (v.2.2 : 𝔸) = X := hFw
    -- the product `exp a · exp b` lies in `H`
    let u : H := ⟨expUnit 𝔸 (v.1 : 𝔸) * expUnit 𝔸 (v.2.1 : 𝔸),
      H.mul_mem (hH.expUnit_mem _ (h𝔞 v.1.2)) (hH.expUnit_mem _ (h𝔟 v.2.1.2))⟩
    have hu : ((u : 𝔸ˣ) : 𝔸) = exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸) := rfl
    have hu𝔥 : (𝔢).symm (exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸)) ∈ 𝔥 := by
      rw [← hu]; exact hH.symm_mem_lie (x := u) (by rw [hu]; exact hvN)
    have hy𝔥 : X ∈ 𝔥 := hH.symm_mem_lie (x := ⟨y, hy⟩) hyO.1
    have hc0 : (v.2.2 : 𝔸) = 0 := by
      refine (Submodule.disjoint_def.1 h𝔠.disjoint) _ ?_ v.2.2.2
      have : (v.2.2 : 𝔸) = X - (𝔢).symm (exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸)) := by
        rw [← hΦv]; abel
      rw [this]
      exact 𝔥.sub_mem hy𝔥 hu𝔥
    have hlog : (𝔢).symm (exp (v.1 : 𝔸) * exp (v.2.1 : 𝔸)) = (𝔢).symm ((y : 𝔸ˣ) : 𝔸) := by
      rw [← hXdef, ← hΦv, hc0, add_zero]
    have := congrArg exp hlog
    rwa [hH.exp_symm hvN, hH.exp_symm hyO.1] at this

end IsExpLieAlgebra

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
/-- There is a complement `𝔭'` of `𝔭 ⊓ 𝔨` inside `𝔭` with `𝔭' ⊓ 𝔨 = 0`. -/
theorem exists_inf_complement (𝔭 𝔨 : Submodule ℝ 𝔸) :
    ∃ 𝔭' : Submodule ℝ 𝔸, 𝔭' ≤ 𝔭 ∧ 𝔭 ≤ 𝔭' ⊔ (𝔭 ⊓ 𝔨) ∧ Disjoint 𝔭' (𝔭 ⊓ 𝔨) ∧
      Disjoint 𝔭' 𝔨 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (𝔭 ⊓ 𝔨)
  refine ⟨𝔭 ⊓ C, inf_le_left, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (𝔭 ⊓ 𝔨) ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.1 hx'
    have hcp : c ∈ 𝔭 := by
      have : c = (y + c) - y := by abel
      rw [this]; exact 𝔭.sub_mem hx hy.1
    rw [add_comm]
    exact Submodule.add_mem_sup ⟨hcp, hc⟩ hy
  · exact hC.disjoint.symm.mono_left inf_le_right
  · rw [Submodule.disjoint_def]
    intro x hx hxk
    exact (Submodule.disjoint_def.1 hC.disjoint) x ⟨hx.1, hxk⟩ hx.2

section Dimension

omit [FiniteDimensional ℝ 𝔸] in
/-- The Lie algebra of a closed subgroup `P ≤ G` is contained in that of `G`. -/
theorem lieSubmodule_mono {G P : Subgroup 𝔸ˣ} (hG : IsClosed (G : Set 𝔸ˣ))
    (hP : IsClosed (P : Set 𝔸ˣ)) (hPG : P ≤ G) : lieSubmodule P hP ≤ lieSubmodule G hG :=
  fun _ hX t => hPG (hX t)

/-- The image in `𝔸` of a closed subgroup `G` of `𝔸ˣ` has Hausdorff dimension at least the
dimension of its Lie algebra. The image contains the exponential of a neighbourhood of `0` in the
Lie algebra, and the differentiable local logarithm maps it back onto that neighbourhood. -/
theorem finrank_le_dimH_image (G : Subgroup 𝔸ˣ) (hG : IsClosed (G : Set 𝔸ˣ)) :
    (finrank ℝ (lieSubmodule G hG) : ℝ≥0∞) ≤ dimH (Units.val '' (G : Set 𝔸ˣ)) := by
  set 𝔤 := lieSubmodule G hG
  have hGe := isExpLieAlgebra_of_isClosed G hG
  set S' : Set 𝔸 := Subtype.val '' (Subtype.val ⁻¹' (𝔢).source : Set 𝔤) with hS'def
  have hS'src : S' ⊆ (𝔢).source := by rintro _ ⟨X, hX, rfl⟩; exact hX
  have hiso : Isometry (Subtype.val : 𝔤 → 𝔸) := 𝔤.subtypeₗᵢ.isometry
  have hS' : dimH S' = finrank ℝ 𝔤 := by
    rw [hS'def, hiso.dimH_image]
    refine Real.dimH_of_mem_nhds (x := (0 : 𝔤)) ?_
    exact ((𝔢).open_source.preimage continuous_subtype_val).mem_nhds
      (zero_mem_expPartialHomeomorph_source 𝔸)
  have hlog : (𝔢).symm '' (exp '' S') = S' := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id S']
    exact Set.image_congr fun x hx => (𝔢).left_inv (hS'src hx)
  have htarget : exp '' S' ⊆ (𝔢).target := by
    rintro _ ⟨x, hx, rfl⟩; exact (𝔢).map_source (hS'src hx)
  have hdiff : DifferentiableOn ℝ (𝔢).symm (exp '' S') :=
    ((contDiffOn_expPartialHomeomorph_symm 𝔸 (n := 1)).differentiableOn one_ne_zero).mono htarget
  have hsub : exp '' S' ⊆ Units.val '' (G : Set 𝔸ˣ) := by
    rintro _ ⟨_, ⟨X, -, rfl⟩, rfl⟩
    exact ⟨expUnit 𝔸 (X : 𝔸), hGe.expUnit_mem _ X.2, rfl⟩
  calc (finrank ℝ 𝔤 : ℝ≥0∞) = dimH S' := hS'.symm
    _ = dimH ((𝔢).symm '' (exp '' S')) := by rw [hlog]
    _ ≤ dimH (exp '' S') := hdiff.dimH_image_le
    _ ≤ dimH (Units.val '' (G : Set 𝔸ˣ)) := dimH_mono hsub

/-- **Lie algebra of a product of two closed subgroups.** Let `G`, `P`, `K` be closed subgroups of
`𝔸ˣ` with `P, K ≤ G` such that every element of `G` is a product `q k` with `q ∈ P`, `k ∈ K`. Then
`𝔤 = 𝔭 ⊔ 𝔨` for their Lie algebras.

Choose a complement `𝔭'` of `𝔭 ⊓ 𝔨` in `𝔭`. Near every point `q₀` of `P`, an element of `P`
is `q₀ exp A exp B` with `A ∈ 𝔭'`, `B ∈ 𝔭 ⊓ 𝔨` (`exists_exp_mul_exp`), and near every point `k₀` of
`K`, an element of `K` is `exp C k₀` with `C ∈ 𝔨`. Covering `P` and `K` by countably many such
neighbourhoods shows that `G` is contained in a countable union of ranges of the smooth maps
`(A, C) ↦ q₀ exp A exp C k₀` on `𝔭' × 𝔨`, so the Hausdorff dimension of `G` is at most
`dim 𝔭' + dim 𝔨 ≤ dim (𝔭 ⊔ 𝔨)`. It is at least `dim 𝔤` (`finrank_le_dimH_image`), and
`𝔭 ⊔ 𝔨 ≤ 𝔤`. -/
theorem lieSubmodule_eq_sup_of_forall_mul {G P K : Subgroup 𝔸ˣ} (hG : IsClosed (G : Set 𝔸ˣ))
    (hP : IsClosed (P : Set 𝔸ˣ)) (hK : IsClosed (K : Set 𝔸ˣ)) (hPG : P ≤ G) (hKG : K ≤ G)
    (hcover : ∀ g ∈ G, ∃ q ∈ P, ∃ k ∈ K, q * k = g) :
    lieSubmodule G hG = lieSubmodule P hP ⊔ lieSubmodule K hK := by
  set 𝔤 := lieSubmodule G hG
  set 𝔭 := lieSubmodule P hP
  set 𝔨 := lieSubmodule K hK
  have hle : 𝔭 ⊔ 𝔨 ≤ 𝔤 := sup_le (lieSubmodule_mono hG hP hPG) (lieSubmodule_mono hG hK hKG)
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  obtain ⟨𝔭', h𝔭'𝔭, h𝔭sup, h𝔭'disj, h𝔭'𝔨⟩ := exists_inf_complement 𝔭 𝔨
  have hPe := isExpLieAlgebra_of_isClosed P hP
  have hKe := isExpLieAlgebra_of_isClosed K hK
  obtain ⟨O, α, β, hO, h1O, -, -, hαβ, hab⟩ :=
    hPe.exists_exp_mul_exp h𝔭'𝔭 inf_le_left h𝔭sup h𝔭'disj
  -- countable covers of `P` and `K`
  have := secondCountableTopology_subgroup P
  have := secondCountableTopology_subgroup K
  have hVP : ∀ q : P, {u : P | (((q⁻¹ * u : P) : 𝔸ˣ) : 𝔸) ∈ O} ∈ 𝓝 q := fun q =>
    (hO.preimage ((continuous_val_val P).comp (continuous_const.mul continuous_id))).mem_nhds
      (by show (((q⁻¹ * q : P) : 𝔸ˣ) : 𝔸) ∈ O; rw [inv_mul_cancel]; exact h1O)
  have hVK : ∀ k : K, {u : K | (((u * k⁻¹ : K) : 𝔸ˣ) : 𝔸) ∈ hKe.nhdOne} ∈ 𝓝 k := fun k =>
    (hKe.isOpen_nhdOne.preimage
      ((continuous_val_val K).comp (continuous_id.mul continuous_const))).mem_nhds
      (by show (((k * k⁻¹ : K) : 𝔸ˣ) : 𝔸) ∈ hKe.nhdOne; rw [mul_inv_cancel]; exact hKe.one_mem_nhdOne)
  obtain ⟨sP, hsP, hsPU⟩ := TopologicalSpace.countable_cover_nhds hVP
  obtain ⟨sK, hsK, hsKU⟩ := TopologicalSpace.countable_cover_nhds hVK
  have := hsP.to_subtype
  have := hsK.to_subtype
  -- the covering maps
  let Φ : P → K → 𝔭' × 𝔨 → 𝔸 := fun q k v =>
    ((q : 𝔸ˣ) : 𝔸) * exp (v.1 : 𝔸) * exp (v.2 : 𝔸) * ((k : 𝔸ˣ) : 𝔸)
  have hΦ : ∀ q k, Differentiable ℝ (Φ q k) := fun q k =>
    ((((contDiff_const.mul ((contDiff_exp 𝔸).comp (𝔭'.subtypeL.contDiff.comp contDiff_fst))).mul
      ((contDiff_exp 𝔸).comp (𝔨.subtypeL.contDiff.comp contDiff_snd))).mul
      contDiff_const).differentiable (n := 1) one_ne_zero)
  have hcov : Units.val '' (G : Set 𝔸ˣ) ⊆ ⋃ ij : sP × sK, range (Φ ij.1 ij.2) := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨q, hq, k, hk, rfl⟩ := hcover g hg
    have hqU : (⟨q, hq⟩ : P) ∈ ⋃ x ∈ sP, {u : P | (((x⁻¹ * u : P) : 𝔸ˣ) : 𝔸) ∈ O} := by
      rw [hsPU]; exact mem_univ _
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 hqU
    set y : 𝔸ˣ := (i : 𝔸ˣ)⁻¹ * q with hydef
    have hyP : y ∈ P := P.mul_mem (P.inv_mem i.2) hq
    have hyO : (y : 𝔸) ∈ O := hqi
    have hy := hab y hyP hyO
    set a := α (y : 𝔸)
    set b := β (y : 𝔸)
    have ha : a ∈ 𝔭' := (hαβ _).1
    have hb : b ∈ 𝔨 := (Submodule.mem_inf.1 (hαβ _).2).2
    set k'' : 𝔸ˣ := expUnit 𝔸 b * k with hk''def
    have hk''K : k'' ∈ K := K.mul_mem (hKe.expUnit_mem b hb) hk
    have hkU : (⟨k'', hk''K⟩ : K) ∈
        ⋃ x ∈ sK, {u : K | (((u * x⁻¹ : K) : 𝔸ˣ) : 𝔸) ∈ hKe.nhdOne} := by
      rw [hsKU]; exact mem_univ _
    obtain ⟨j, hj, hkj⟩ := mem_iUnion₂.1 hkU
    set c := (𝔢).symm ((((⟨k'', hk''K⟩ * j⁻¹ : K) : 𝔸ˣ) : 𝔸)) with hcdef
    have hc : c ∈ 𝔨 := hKe.symm_mem_lie hkj
    have hec : exp c = ((k'' * (j : 𝔸ˣ)⁻¹ : 𝔸ˣ) : 𝔸) := hKe.exp_symm hkj
    refine mem_iUnion.2 ⟨(⟨i, hi⟩, ⟨j, hj⟩), ⟨(⟨a, ha⟩, ⟨c, hc⟩), ?_⟩⟩
    have e1 : exp a * exp b = ((i : 𝔸ˣ)⁻¹ : 𝔸ˣ) * (q : 𝔸) := by
      rw [hy, hydef, Units.val_mul]
    have e2 : exp c * ((j : 𝔸ˣ) : 𝔸) = exp b * (k : 𝔸) := by
      rw [hec, Units.val_mul, Units.inv_mul_cancel_right, hk''def, Units.val_mul, coe_expUnit]
    show ((i : 𝔸ˣ) : 𝔸) * exp a * exp c * ((j : 𝔸ˣ) : 𝔸) = ((q * k : 𝔸ˣ) : 𝔸)
    rw [mul_assoc _ (exp c), e2, ← mul_assoc, mul_assoc _ (exp a), e1, Units.mul_inv_cancel_left,
      Units.val_mul]
  have hup : dimH (Units.val '' (G : Set 𝔸ˣ)) ≤ (finrank ℝ (𝔭' × 𝔨) : ℝ≥0∞) := by
    refine (dimH_mono hcov).trans ?_
    rw [dimH_iUnion]
    exact iSup_le fun ij => (hΦ ij.1 ij.2).dimH_range_le
  have hrank : finrank ℝ (𝔭' × 𝔨) ≤ finrank ℝ ↥(𝔭 ⊔ 𝔨) := by
    rw [Module.finrank_prod, ← Submodule.finrank_sup_add_finrank_inf_eq, h𝔭'𝔨.eq_bot,
      finrank_bot, add_zero]
    exact Submodule.finrank_mono (sup_le_sup_right h𝔭'𝔭 _)
  have h := (finrank_le_dimH_image G hG).trans hup
  exact (Nat.cast_le.1 h).trans hrank

/-- **Smooth local sections of the multiplication `P × K → G`.** Let `G`, `P`, `K` be closed
subgroups of `𝔸ˣ` with `P, K ≤ G` such that every element of `G` is a product `q k` with `q ∈ P`,
`k ∈ K`. Every `g₀ ∈ G` has an open neighbourhood `U` in `𝔸` with smooth maps `σ`, `τ` on `U` such
that every `g ∈ G` in `U` is `q k` with `q ∈ P`, `k ∈ K`, `q = σ g`, `k = τ g`.

Write `g₀ = q₀ k₀`. Since `𝔤 = 𝔭 ⊔ 𝔨` (`lieSubmodule_eq_sup_of_forall_mul`), `𝔤` is the
direct sum of `𝔨` and a complement `𝔭' ≤ 𝔭` of `𝔭 ⊓ 𝔨`. By `exists_exp_mul_exp`, an element `y ∈ G`
near `1` is `exp (α y) exp (β y)` with `α y ∈ 𝔭'` and `β y ∈ 𝔨` smooth in `y`. Apply this to
`y = q₀⁻¹ g k₀⁻¹` and take `σ g = q₀ exp (α y)`, `τ g = exp (β y) k₀`. -/
theorem exists_local_mul_sections {G P K : Subgroup 𝔸ˣ} (hG : IsClosed (G : Set 𝔸ˣ))
    (hP : IsClosed (P : Set 𝔸ˣ)) (hK : IsClosed (K : Set 𝔸ˣ)) (hPG : P ≤ G) (hKG : K ≤ G)
    (hcover : ∀ g ∈ G, ∃ q ∈ P, ∃ k ∈ K, q * k = g) {g₀ : 𝔸ˣ} (hg₀ : g₀ ∈ G) :
    ∃ (U : Set 𝔸) (σ τ : 𝔸 → 𝔸), IsOpen U ∧ (g₀ : 𝔸) ∈ U ∧ ContDiffOn ℝ ∞ σ U ∧
      ContDiffOn ℝ ∞ τ U ∧ ∀ g ∈ G, (g : 𝔸) ∈ U →
        ∃ q ∈ P, ∃ k ∈ K, (q : 𝔸) = σ g ∧ (k : 𝔸) = τ g ∧ q * k = g := by
  set 𝔭 := lieSubmodule P hP
  set 𝔨 := lieSubmodule K hK
  have hGe := isExpLieAlgebra_of_isClosed G hG
  have hPe := isExpLieAlgebra_of_isClosed P hP
  have hKe := isExpLieAlgebra_of_isClosed K hK
  obtain ⟨𝔭', h𝔭'𝔭, h𝔭sup, -, h𝔭'𝔨⟩ := exists_inf_complement 𝔭 𝔨
  have h𝔤 := lieSubmodule_eq_sup_of_forall_mul hG hP hK hPG hKG hcover
  have h𝔭'𝔤 : 𝔭' ≤ lieSubmodule G hG := h𝔭'𝔭.trans (lieSubmodule_mono hG hP hPG)
  have h𝔨𝔤 : 𝔨 ≤ lieSubmodule G hG := lieSubmodule_mono hG hK hKG
  have hsup : lieSubmodule G hG ≤ 𝔭' ⊔ 𝔨 := by
    rw [h𝔤]
    exact sup_le (h𝔭sup.trans (sup_le_sup_left inf_le_right _)) le_sup_right
  obtain ⟨O, α, β, hO, h1O, hα, hβ, hαβ, hab⟩ := hGe.exists_exp_mul_exp h𝔭'𝔤 h𝔨𝔤 hsup h𝔭'𝔨
  obtain ⟨q₀, hq₀, k₀, hk₀, rfl⟩ := hcover g₀ hg₀
  set L : 𝔸 → 𝔸 := fun x => ((q₀⁻¹ : 𝔸ˣ) : 𝔸) * x * ((k₀⁻¹ : 𝔸ˣ) : 𝔸) with hLdef
  have hL : ContDiff ℝ ∞ L := (contDiff_const.mul contDiff_id).mul contDiff_const
  refine ⟨L ⁻¹' O, fun x => (q₀ : 𝔸) * exp (α (L x)), fun x => exp (β (L x)) * (k₀ : 𝔸),
    hO.preimage hL.continuous, ?_, ?_, ?_, ?_⟩
  · show ((q₀⁻¹ : 𝔸ˣ) : 𝔸) * ((q₀ * k₀ : 𝔸ˣ) : 𝔸) * ((k₀⁻¹ : 𝔸ˣ) : 𝔸) ∈ O
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_left, mul_inv_cancel, Units.val_one]
    exact h1O
  · exact contDiffOn_const.mul
      ((contDiff_exp 𝔸).comp_contDiffOn (hα.comp hL.contDiffOn (fun _ hx => hx)))
  · exact ((contDiff_exp 𝔸).comp_contDiffOn (hβ.comp hL.contDiffOn (fun _ hx => hx))).mul
      contDiffOn_const
  · intro g hg hgU
    set y : 𝔸ˣ := q₀⁻¹ * g * k₀⁻¹ with hydef
    have hyG : y ∈ G := G.mul_mem (G.mul_mem (G.inv_mem (hPG hq₀)) hg) (G.inv_mem (hKG hk₀))
    have hyL : (y : 𝔸) = L g := by simp only [hydef, hLdef, Units.val_mul]
    have hyO : (y : 𝔸) ∈ O := hyL ▸ hgU
    have hy := hab y hyG hyO
    refine ⟨q₀ * expUnit 𝔸 (α (L g)), P.mul_mem hq₀ (hPe.expUnit_mem _ (h𝔭'𝔭 (hαβ _).1)),
      expUnit 𝔸 (β (L g)) * k₀, K.mul_mem (hKe.expUnit_mem _ (hαβ _).2) hk₀, by simp, by simp, ?_⟩
    have hu : expUnit 𝔸 (α (L g)) * expUnit 𝔸 (β (L g)) = y := by
      apply Units.ext
      rw [Units.val_mul, coe_expUnit, coe_expUnit, ← hyL]
      exact hy
    calc q₀ * expUnit 𝔸 (α (L g)) * (expUnit 𝔸 (β (L g)) * k₀)
        = q₀ * (expUnit 𝔸 (α (L g)) * expUnit 𝔸 (β (L g))) * k₀ := by simp only [mul_assoc]
      _ = g := by rw [hu, hydef]; group

end Dimension

end Langlands.LinearLieGroup
