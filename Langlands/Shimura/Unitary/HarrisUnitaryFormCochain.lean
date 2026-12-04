import Langlands.Shimura.Unitary.HarrisUnitaryBallFrame
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Langlands.Shimura.Unitary.HarrisUnitaryChart
import Langlands.Shimura.Unitary.HarrisUnitarySmoothInduction
import Langlands.Analysis.SmoothFormResolution

/-!
# Invariant forms on the negative-line ball as relative Lie cochains

Let `Δ` be a subgroup of the norm-one group `G`, let `ρ` be a representation of `G` on a
finite-dimensional complex space `W`, and let `e : W ≃ F` identify `W` with a normed space. A
smooth `F`-valued `q`-form `α` on the negative-line ball is `Δ`-invariant
(`harrisInvariantForms`) when `ρ(δ) e⁻¹ α(z) = e⁻¹ α(δ z) ∘ D(δ)(z)` for `δ ∈ Δ`.

Such a form gives, for each tuple `y` of tangents in the real Lie model, the function
`g ↦ e⁻¹ α(g · 0)(frame(g) y)` on the group, where `frame(g) = D(g ↦ g · 0)(g) ∘ (g ·)` is
`harrisBallFrame g`. This function is left `Δ`-equivariant and smooth in the exponential
charts, so it lies in the smooth induced module, which is the tensor product of the smooth
quotient with `W` (`harrisUnitarySmoothInductionEquiv`). Extending complex-multilinearly from
the real form gives the alternating map `harrisFormCochain` on the complexified Lie algebra.
It vanishes when one argument lies in the compact Lie algebra
(`harrisFormCochain_eq_zero_of_mem`) and is equivariant for the compact subgroup
(`harrisFormCochain_ad`). The passage from the induced module to `C^∞(Δ\G) ⊗ W` is the
untwisting `g ↦ ρ(g)⁻¹ u(g)`, under which the left transformation law becomes left
`Δ`-invariance, so this is the map `ω ↦ ω⁰` from invariant forms to
`Hom_K(Λ^q(𝔤/𝔨), C^∞(Δ\G) ⊗ W)` of Borel–Wallach, *Continuous cohomology*, VII.2.4–2.7. The
cochain evaluates a form only at orbit points `g · 0`, which lie in the ball.
-/

noncomputable section

open Matrix Set NormedSpace
open scoped ContDiff Matrix.Norms.Operator Topology TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "J" => signatureMatrix (r + 1) r
local notation "v" => harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
local notation "o" => harrisBallOrigin r
local notation "Ub" => harrisNegativeBallSet r
local notation "RF" => harrisUnitaryLieRealForm (r + 1) I d
local notation "ι" => harrisUnitaryLieModelInclusion (r + 1) I d

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- A form-valued function precomposed with a varying continuous linear map is smooth. -/
private theorem contDiffOn_compContinuousLinearMap {D E₁ E₂ F₁ : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {q : ℕ}
    {A : D → E₂ [⋀^Fin q]→L[ℝ] F₁} {B : D → E₁ →L[ℝ] E₂} {s : Set D}
    (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s) :
    ContDiffOn ℝ ∞ (fun x => (A x).compContinuousLinearMap (B x)) s := by
  have hc : ContDiff ℝ ∞ (fun l : E₁ →L[ℝ] E₂ =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM l :
        (E₂ [⋀^Fin q]→L[ℝ] F₁) →L[ℝ] (E₁ [⋀^Fin q]→L[ℝ] F₁))) :=
    contDiffOn_univ.mp
      (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (hc.comp_contDiffOn hB).clm_apply hA

/-- Evaluating a smooth family of alternating maps at a fixed tuple is smooth. -/
private theorem contDiffOn_apply_const {D E₁ F₁ : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] {q : ℕ} {β : D → E₁ [⋀^Fin q]→L[ℝ] F₁} {s : Set D}
    (h : ContDiffOn ℝ ∞ β s) (w : Fin q → E₁) : ContDiffOn ℝ ∞ (fun x => β x w) s :=
  (ContinuousAlternatingMap.apply ℝ E₁ F₁ w).contDiff.comp_contDiffOn h

/-! ## Pullback of forms to ambient matrices -/

variable (r I) in
/-- The topology of the operator norm on tuples of matrices. It agrees definitionally with the
product topology; preferring it lets instance search find the normed structure on spaces of
continuous alternating maps out of matrix tuples. -/
abbrev harrisMatrixTupleNormTopology : TopologicalSpace M :=
  @UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedAddCommGroup.toPseudoMetricSpace _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))

attribute [local instance high] harrisMatrixTupleNormTopology

variable (d) in
/-- The pullback of a form on the ball along the orbit map. -/
def harrisOrbitPullback {q : ℕ} (α : V → V [⋀^Fin q]→L[ℝ] F) (a : M) :=
  (α (harrisOrbitMap d a)).compContinuousLinearMap (fderiv ℝ (harrisOrbitMap d) a)

variable (d) in
/-- The pullback along the orbit map, evaluated on left translates: at `a = g` it is the form
`α(g · 0)` composed with the frame at `g`. -/
def harrisFramePullback {q : ℕ} (α : V → V [⋀^Fin q]→L[ℝ] F) (a : M) :=
  (harrisOrbitPullback d α a).compContinuousLinearMap (ContinuousLinearMap.mul ℝ M a)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem harrisFramePullback_harrisUnitaryMatrix_apply {q : ℕ} (α : V → V [⋀^Fin q]→L[ℝ] F)
    (g : G) (w : Fin q → M) :
    harrisFramePullback d α (v g) w = α (g • o).val (fun i => harrisBallFrame g (w i)) := rfl

variable (r I d) in
/-- The ambient tuples in the domain of the orbit map that map into the ball. -/
def harrisOrbitBallDomain : Set M := harrisOrbitDomain r I d ∩ harrisOrbitMap d ⁻¹' Ub

omit [DecidableEq I] in
theorem isOpen_harrisOrbitBallDomain : IsOpen (harrisOrbitBallDomain r I d) :=
  contDiffOn_harrisOrbitMap.continuousOn.isOpen_inter_preimage isOpen_harrisOrbitDomain
    (isOpen_harrisNegativeBallSet r)

omit [Fintype I] in
theorem harrisUnitaryMatrix_mem_harrisOrbitBallDomain (g : G) :
    v g ∈ harrisOrbitBallDomain r I d :=
  ⟨harrisUnitaryMatrix_mem_harrisOrbitDomain g, (g • o).property⟩

omit [DecidableEq I] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem contDiffOn_harrisOrbitPullback {q : ℕ} {α : V → V [⋀^Fin q]→L[ℝ] F}
    (hα : ContDiffOn ℝ ∞ α Ub) :
    ContDiffOn ℝ ∞ (harrisOrbitPullback d α) (harrisOrbitBallDomain r I d) := by
  have hP : ContDiffOn ℝ ∞ (harrisOrbitMap d) (harrisOrbitBallDomain r I d) :=
    contDiffOn_harrisOrbitMap.mono inter_subset_left
  have hDP : ContDiffOn ℝ ∞ (fderiv ℝ (harrisOrbitMap d)) (harrisOrbitBallDomain r I d) :=
    (contDiffOn_harrisOrbitMap.fderiv_of_isOpen isOpen_harrisOrbitDomain (by simp)).mono
      inter_subset_left
  exact contDiffOn_compContinuousLinearMap (hα.comp hP fun _ ha => ha.2) hDP

omit [DecidableEq I] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem contDiffOn_harrisFramePullback {q : ℕ} {α : V → V [⋀^Fin q]→L[ℝ] F}
    (hα : ContDiffOn ℝ ∞ α Ub) :
    ContDiffOn ℝ ∞ (harrisFramePullback d α) (harrisOrbitBallDomain r I d) :=
  contDiffOn_compContinuousLinearMap (contDiffOn_harrisOrbitPullback hα)
    (ContinuousLinearMap.mul ℝ M).contDiff.contDiffOn

/-! ## Invariant forms -/

variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable (Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d))
  (ρ : Representation ℂ (HarrisUnitaryGroup (r + 1) I d) W) (e : W ≃ₗ[ℂ] F)

/-- Ambient `q`-form fields whose restriction to the ball is smooth and invariant under `Δ`,
with coefficients transported from `ρ` by `e`. Values outside the ball are unrestricted. -/
def harrisInvariantForms (q : ℕ) : Submodule ℂ (V → V [⋀^Fin q]→L[ℝ] F) where
  carrier := {α | ContDiffOn ℝ ∞ α Ub ∧ ∀ (δ : Δ) {z : V}, z ∈ Ub → ∀ w : Fin q → V,
      e.symm (α (harrisBallMap δ.val z) (fun i => fderiv ℝ (harrisBallMap δ.val) z (w i))) =
        ρ δ.val (e.symm (α z w))}
  zero_mem' := ⟨contDiffOn_const, fun _ _ _ _ => by simp⟩
  add_mem' {α α'} hα hα' := ⟨hα.1.add hα'.1, fun δ z hz w => by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, map_add, hα.2 δ hz w,
      hα'.2 δ hz w]⟩
  smul_mem' c α hα := ⟨hα.1.const_smul c, fun δ z hz w => by
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, map_smul, hα.2 δ hz w]⟩

/-! ## The real frame cochain -/

variable (I d) in
/-- The real alternating map `y ↦ (g ↦ α(g · 0)(frame(g) y))` attached to a form. -/
def harrisFrameCochainReal (q : ℕ) :
    (V → V [⋀^Fin q]→L[ℝ] F) →ₗ[ℂ] S [⋀^Fin q]→ₗ[ℝ] (G → F) where
  toFun α := AlternatingMap.pi fun g =>
    (harrisFramePullback d α (v g)).toAlternatingMap.compLinearMap (S : Submodule ℝ M).subtype
  map_add' α α' := by
    ext y g
    rfl
  map_smul' c α := by
    ext y g
    rfl

theorem harrisFrameCochainReal_apply {q : ℕ} (α : V → V [⋀^Fin q]→L[ℝ] F) (y : Fin q → S)
    (g : G) :
    harrisFrameCochainReal I d q α y g = α (g • o).val (fun i => harrisBallFrame g (y i : M)) :=
  rfl

/-- The complex alternating map on the complexified Lie algebra extending the real frame
cochain, with coefficients transported back to `W`. -/
def harrisFrameCochain (q : ℕ) :
    (V → V [⋀^Fin q]→L[ℝ] F) →ₗ[ℂ] L [⋀^Fin q]→ₗ[ℂ] (G → W) :=
  LinearMap.compAlternatingMapₗ ℂ ((e.symm : F →ₗ[ℂ] W).compLeft G) ∘ₗ
    ((RF).alternatingExtendₗ q) ∘ₗ harrisFrameCochainReal I d q

theorem harrisFrameCochain_apply_incl {q : ℕ} (α : V → V [⋀^Fin q]→L[ℝ] F) (y : Fin q → S)
    (g : G) :
    harrisFrameCochain e q α (fun k => ι (y k)) g =
      e.symm (α (g • o).val (fun i => harrisBallFrame g (y i : M))) := by
  have h := (RF).alternatingExtendₗ_apply_incl (harrisFrameCochainReal I d q α) y
  have h' := congrFun h g
  change e.symm ((RF).alternatingExtendₗ q (harrisFrameCochainReal I d q α)
    (fun k => (RF).incl (y k)) g) = _
  rw [h']
  rfl

/-! ## Membership in the smooth induced module -/

variable {Δ ρ e}

/-- The frame cochain of an invariant form, on a real tuple, lies in the smooth induced
module. -/
theorem harrisFrameCochain_incl_mem [FiniteDimensional ℂ F] {q : ℕ}
    {α : V → V [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ harrisInvariantForms Δ ρ e q) (y : Fin q → S) :
    harrisFrameCochain e q α (fun k => ι (y k)) ∈ harrisUnitarySmoothInduced Δ ρ := by
  have hfun : harrisFrameCochain e q α (fun k => ι (y k)) =
      fun g => e.symm (harrisFramePullback d α (v g) (fun i => (y i : M))) :=
    funext fun g => harrisFrameCochain_apply_incl e α y g
  rw [hfun]
  refine ⟨fun δ g => ?_, fun x ℓ => ?_⟩
  · change e.symm (α ((δ.val * g) • o).val (fun i => harrisBallFrame (δ.val * g) (y i : M))) =
      ρ δ.val (e.symm (α (g • o).val (fun i => harrisBallFrame g (y i : M))))
    have h1 : ((δ.val * g) • o).val = harrisBallMap δ.val (g • o).val := by
      rw [mul_smul]
      rfl
    have h2 : (fun i => harrisBallFrame (δ.val * g) (y i : M)) =
        fun i => fderiv ℝ (harrisBallMap δ.val) (g • o).val (harrisBallFrame g (y i : M)) :=
      funext fun i => harrisBallFrame_mul _ _ _
    rw [h1, h2]
    exact hα.2 δ (g • o).property _
  · let ℓc : F →L[ℝ] ℂ :=
      (LinearMap.toContinuousLinearMap (ℓ ∘ₗ (e.symm : F →ₗ[ℂ] W))).restrictScalars ℝ
    have hon : ContDiffOn ℝ ∞ (fun a => ℓc (harrisFramePullback d α a (fun i => (y i : M))))
        (harrisOrbitBallDomain r I d) :=
      ℓc.contDiff.comp_contDiffOn
        (contDiffOn_apply_const (contDiffOn_harrisFramePullback hα.1) _)
    have hat := hon.contDiffAt (isOpen_harrisOrbitBallDomain.mem_nhds
      (harrisUnitaryMatrix_mem_harrisOrbitBallDomain x))
    have hat' : ContDiffAt ℝ ∞ (fun a => ℓc (harrisFramePullback d α a (fun i => (y i : M))))
        (v (harrisUnitaryExp (r + 1) I d 0 * x)) := by
      rw [harrisUnitaryExp_zero, one_mul]
      exact hat
    have hcomp := hat'.comp (0 : S) (contDiff_harrisUnitaryMatrix_exp_mul x).contDiffAt
    exact hcomp

/-- The frame cochain of an invariant form takes values in the smooth induced module. -/
theorem harrisFrameCochain_mem [FiniteDimensional ℂ F] {q : ℕ} {α : V → V [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ harrisInvariantForms Δ ρ e q) (x : Fin q → L) :
    harrisFrameCochain e q α x ∈ harrisUnitarySmoothInduced Δ ρ :=
  (RF).multilinear_mem (harrisFrameCochain e q α).toMultilinearMap _
    (fun y => harrisFrameCochain_incl_mem hα y) x

/-! ## The cochain of an invariant form

Relativity of these cochains for invariant zero extensions is proved in
`Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyComparison`. -/

variable {ξ : HarrisUnitaryLieAlgebra (r + 1) I →ₗ⁅ℂ⁆ Module.End ℂ W} [Module.Finite ℂ W]
  [FiniteDimensional ℂ F] (hξ : IsHarrisUnitaryDifferential ρ ξ)

local notation "Q" => harrisUnitarySmoothQuotient (r + 1) I d Δ

variable (Δ e) in
/-- The frame cochain of an invariant form, as an alternating map into the smooth induced
module. -/
def harrisFrameCochainInduced (q : ℕ) :
    harrisInvariantForms Δ ρ e q →ₗ[ℂ] L [⋀^Fin q]→ₗ[ℂ] harrisUnitarySmoothInduced Δ ρ where
  toFun α := (harrisFrameCochain e q α.1).codRestrict _ (harrisFrameCochain_mem α.2)
  map_add' α α' := AlternatingMap.ext fun x => Subtype.ext (by
    change harrisFrameCochain e q (α.1 + α'.1) x =
      harrisFrameCochain e q α.1 x + harrisFrameCochain e q α'.1 x
    rw [map_add]
    rfl)
  map_smul' c α := AlternatingMap.ext fun x => Subtype.ext (by
    change harrisFrameCochain e q (c • α.1) x = c • harrisFrameCochain e q α.1 x
    rw [map_smul]
    rfl)

variable (Δ e) in
/-- The alternating map on the complexified Lie algebra attached to an invariant form, with
values in `C^∞(Δ\G) ⊗ W` through the tensor realization of smooth induction. -/
def harrisFormCochain (q : ℕ) :
    harrisInvariantForms Δ ρ e q →ₗ[ℂ] L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W) :=
  LinearMap.compAlternatingMapₗ ℂ
      (harrisUnitarySmoothInductionEquiv (Δ := Δ) hξ).symm.toLinearMap ∘ₗ
    harrisFrameCochainInduced Δ e q

/-- The induced function of the cochain of an invariant form is its frame cochain. -/
theorem harrisUnitaryTensorToInduced_harrisFormCochain {q : ℕ}
    (α : harrisInvariantForms Δ ρ e q) (x : Fin q → L) :
    (harrisUnitaryTensorToInduced hξ (harrisFormCochain Δ e hξ q α x)).val =
      harrisFrameCochain e q α.1 x := by
  have h := (harrisUnitarySmoothInductionEquiv hξ).apply_symm_apply
    (harrisFrameCochainInduced Δ e q α x)
  exact congrArg Subtype.val h

/-- On real tangents, the induced function of the cochain of `α` is
`g ↦ e⁻¹ α(g · 0)(frame(g) y)`. -/
theorem harrisUnitaryTensorToInduced_harrisFormCochain_incl {q : ℕ}
    (α : harrisInvariantForms Δ ρ e q) (y : Fin q → S) (g : G) :
    (harrisUnitaryTensorToInduced hξ (harrisFormCochain Δ e hξ q α (fun k => ι (y k)))).val g =
      e.symm (α.1 (g • o).val (fun i => harrisBallFrame g (y i : M))) := by
  rw [harrisUnitaryTensorToInduced_harrisFormCochain]
  exact harrisFrameCochain_apply_incl e α.1 y g

/-- Two tensors with the same induced function are equal. -/
theorem harrisUnitaryTensorToInduced_ext {t t' : Q ⊗[ℂ] W}
    (h : ∀ g : G, (harrisUnitaryTensorToInduced hξ t).val g =
      (harrisUnitaryTensorToInduced hξ t').val g) : t = t' :=
  (harrisUnitarySmoothInductionEquiv hξ).injective (Subtype.ext (funext h))

/-- The cochain of an invariant form vanishes when one argument lies in the compact Lie
algebra. -/
theorem harrisFormCochain_eq_zero_of_mem {q : ℕ} (α : harrisInvariantForms Δ ρ e q)
    (x : Fin q → L) (i : Fin q) (hx : x i ∈ harrisUnitaryCompactLie (r + 1) I d) :
    harrisFormCochain Δ e hξ q α x = 0 := by
  refine (RF).multilinear_eq_zero (N := Q ⊗[ℂ] W) (harrisFormCochain Δ e hξ q α).toMultilinearMap
    (k := (harrisUnitaryCompactLie (r + 1) I d : Set L))
    (kS := {Y : S | (Y : M) d * J = J * (Y : M) d}) (fun X hX => ?_) (fun X hX => ?_)
    (fun y j hy => ?_) x i hx
  · have h := harrisUnitaryLieRealForm_re_commute hX
    rw [Nat.add_sub_cancel] at h
    exact h
  · have h := harrisUnitaryLieRealForm_im_commute hX
    rw [Nat.add_sub_cancel] at h
    exact h
  · have h0 : harrisFormCochain Δ e hξ q α (fun k => ι (y k)) = 0 := by
      refine harrisUnitaryTensorToInduced_ext hξ fun g => ?_
      rw [harrisUnitaryTensorToInduced_harrisFormCochain_incl, map_zero]
      have hj : harrisBallFrame g (y j : M) = 0 := harrisBallFrame_eq_zero g (y j).property hy
      rw [ContinuousAlternatingMap.map_coord_zero _ j hj, map_zero]
      rfl
    exact h0

/-- The cochain of an invariant form is equivariant for the compact subgroup, acting by the
adjoint representation on the Lie algebra and by right translation and `ρ` on the tensor
product. -/
theorem harrisFormCochain_ad {q : ℕ} (α : harrisInvariantForms Δ ρ e q) {k : G} (hk : k ∈ K)
    (x : Fin q → L) :
    harrisFormCochain Δ e hξ q α (fun i => HarrisUnitaryGroup.adjoint (r + 1) I d k (x i)) =
      ((harrisUnitarySmoothRightAction (r + 1) I d Δ).tprod ρ) k
        (harrisFormCochain Δ e hξ q α x) := by
  suffices h : (harrisFormCochain Δ e hξ q α).compLinearMap
      (HarrisUnitaryGroup.adjoint (r + 1) I d k) =
      (((harrisUnitarySmoothRightAction (r + 1) I d Δ).tprod ρ) k).compAlternatingMap
        (harrisFormCochain Δ e hξ q α) from
    congrArg (fun f : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W) => f x) h
  refine (RF).alternating_ext (N' := Q ⊗[ℂ] W) fun y => ?_
  simp only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply]
  refine harrisUnitaryTensorToInduced_ext hξ fun g => ?_
  rw [harrisUnitaryTensorToInduced_rightTranslate]
  have hy : (fun i => HarrisUnitaryGroup.adjoint (r + 1) I d k ((RF).incl (y i))) =
      fun i => ι (harrisUnitaryLieModelAd k (y i)) := rfl
  have hy' : (fun i => (RF).incl (y i)) = fun i => ι (y i) := rfl
  rw [hy, hy', harrisUnitaryTensorToInduced_harrisFormCochain_incl,
    harrisUnitaryTensorToInduced_harrisFormCochain_incl]
  have h1 : ((g * k) • o).val = (g • o).val := harrisOrbitMap_mul_compact (v g) hk
  have h2 : (fun i => harrisBallFrame (g * k) (y i : M)) =
      fun i => harrisBallFrame g (harrisUnitaryLieModelAd k (y i) : M) :=
    funext fun i => harrisBallFrame_mul_compact g hk _
  rw [h1, h2]

end Langlands.Shimura
