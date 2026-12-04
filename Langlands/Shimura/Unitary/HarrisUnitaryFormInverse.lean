import Langlands.Shimura.Unitary.HarrisUnitaryFormCochain

/-!
# Invariant forms from relative cochains

The map `harrisFormCochain` sends an invariant form on the negative-line ball to an alternating
map on the complexified Lie algebra with values in `C^∞(Δ\G) ⊗ W`. This module constructs, for
an alternating map `c`, a form `harrisCochainForm c` on the ball extended by zero outside it.
When `c` vanishes on the compact Lie algebra and is equivariant for the compact subgroup, this
form is an invariant zero extension and `harrisFormCochain` sends it back to `c`.

Every point `z` of the ball is `s(z) · 0` for the explicit section `s = harrisBallSectionAt`,
and the frame at `s(z)` composed with the explicit lift `harrisBallLift` is the derivative of
the action of `s(z)` at the origin. Its inverse is the derivative of the action of `s(z)⁻¹` at
`z` (`harrisBallInverseFrame`), which is smooth in `z` because inversion of continuous linear
maps is smooth. For an alternating map `c` the form `harrisCochainForm` is
`z ↦ (w ↦ e(c(lift(Dφ_{s(z)⁻¹}(z) w))(s(z))))`, where `c(x)(g)` is the value at `g` of the
induced function of `c(x)`.

If `c` vanishes when one argument lies in the compact Lie algebra and is equivariant for the
compact subgroup, the value of this form on the frame at any group point `g` is `e(c(y)(g))`
(`harrisCochainForm_frame`): two lifts differ by elements of the compact Lie algebra, and the
section and `g` differ by an element of the compact subgroup. Consequently the form is smooth
and invariant (`harrisCochainForm_mem`), vanishes outside the ball
(`harrisCochainForm_mem_smoothSections`), and its cochain is `c`
(`harrisFormCochain_harrisCochainForm`).

In the converse direction the cochain of an invariant form determines the restriction of the
form to the ball: an invariant form whose cochain vanishes vanishes on the ball
(`apply_eq_zero_of_harrisFormCochain_eq_zero`), because frames are surjective
(`exists_harrisBallFrame_eq`). The cochain does not see the values of a form outside the ball.
So the bijection holds between invariant zero extensions and cochains that vanish on the
compact Lie algebra and are equivariant for the compact subgroup. This is the bijectivity part
of the comparison of Borel–Wallach, *Continuous cohomology*, VII.2.5.
-/

noncomputable section

open Matrix Set NormedSpace
open scoped ContDiff Matrix.Norms.Operator Topology TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Analysis

/-! ## Finite-dimensional multilinear algebra -/

/-- A real multilinear map expanded in a basis. -/
private theorem multilinear_eq_sum_basis {E N ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup N] [Module ℝ N] [Fintype ι] {q : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin q => E) N) (b : Module.Basis ι ℝ E) (w : Fin q → E) :
    f w = ∑ t : Fin q → ι, (∏ i, b.repr (w i) (t i)) • f (fun i => b (t i)) := by
  have hw : w = fun i => ∑ j, b.repr (w i) j • b j := funext fun i => (b.sum_repr (w i)).symm
  conv_lhs => rw [hw]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MultilinearMap.map_smul_univ]

/-- A real multilinear map on a finite-dimensional normed space is continuous. -/
private theorem continuous_multilinear {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N] {q : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin q => E) N) : Continuous f := by
  let b := Module.finBasis ℝ E
  have h : ⇑f = fun w => ∑ t : Fin q → Fin (Module.finrank ℝ E),
      (∏ i, b.coord (t i) (w i)) • f (fun i => b (t i)) := by
    funext w
    simp only [Module.Basis.coord_apply]
    exact multilinear_eq_sum_basis f b w
  rw [h]
  refine continuous_finsetSum _ fun t _ => ?_
  refine (continuous_finsetProd _ fun i _ => ?_).smul continuous_const
  exact (b.coord (t i)).continuous_of_finiteDimensional.comp (continuous_apply i)

/-- An alternating map on a finite-dimensional real space, as a continuous alternating map. -/
private def toContinuousAlternating {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N] {q : ℕ}
    (f : E [⋀^Fin q]→ₗ[ℝ] N) : E [⋀^Fin q]→L[ℝ] N where
  toContinuousMultilinearMap := ⟨f.toMultilinearMap, continuous_multilinear f.toMultilinearMap⟩
  map_eq_zero_of_eq' v _ _ h hij := f.map_eq_zero_of_eq v h hij

/-- A complex alternating map regarded as a real alternating map. -/
private def alternatingRestrictScalars {A N : Type*} [AddCommGroup A] [Module ℂ A] [Module ℝ A]
    [IsScalarTower ℝ ℂ A] [AddCommGroup N] [Module ℂ N] [Module ℝ N] [IsScalarTower ℝ ℂ N]
    {q : ℕ} (f : A [⋀^Fin q]→ₗ[ℂ] N) : A [⋀^Fin q]→ₗ[ℝ] N where
  toMultilinearMap := f.toMultilinearMap.restrictScalars ℝ
  map_eq_zero_of_eq' v _ _ h hij := f.map_eq_zero_of_eq v h hij

/-- An alternating map vanishing when one argument lies in `k` takes the same value on tuples
whose differences lie in `k`. -/
private theorem alternating_eq_of_sub_mem {A N : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommMonoid N] [Module ℂ N] {q : ℕ} (f : A [⋀^Fin q]→ₗ[ℂ] N) {k : Set A}
    (h0 : ∀ (x : Fin q → A) (i : Fin q), x i ∈ k → f x = 0) {x x' : Fin q → A}
    (hx : ∀ i, x i - x' i ∈ k) : f x = f x' := by
  have h := f.toMultilinearMap.map_add_univ (fun i => x i - x' i) x'
  have hs : (fun i => x i - x' i) + x' = x := funext fun i => sub_add_cancel (x i) (x' i)
  rw [hs] at h
  rw [show f x = f.toMultilinearMap x from rfl, h, Finset.sum_eq_single ∅]
  · rw [Finset.piecewise_empty]
    rfl
  · intro s _ hs'
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs'
    refine h0 _ i ?_
    rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact hx i
  · intro h'
    exact absurd (Finset.mem_univ _) h'

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "v" => harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
local notation "o" => harrisBallOrigin r
local notation "Ub" => harrisNegativeBallSet r
local notation "RF" => harrisUnitaryLieRealForm (r + 1) I d
local notation "ι" => harrisUnitaryLieModelInclusion (r + 1) I d

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] harrisMatrixTupleNormTopology

/-! ## Inverting frames -/

omit [Fintype I] in
/-- The derivative of the action of `g⁻¹` at `g z` inverts the derivative of the action of `g`
at `z`. -/
theorem fderiv_harrisBallMap_inv_apply (g : G) {z : V} (hz : z ∈ Ub) (w : V) :
    fderiv ℝ (harrisBallMap g⁻¹) (harrisBallMap g z) (fderiv ℝ (harrisBallMap g) z w) = w := by
  have h := fderiv_action_mul (isOpen_harrisNegativeBallSet r)
    (fun g : G => contDiffOn_harrisBallMap g) (fun g x => harrisBallMap_val g x) g⁻¹ g hz
  rw [inv_mul_cancel, fderiv_action_one (isOpen_harrisNegativeBallSet r)
    (fun g x => harrisBallMap_val g x) hz] at h
  exact (congrArg (fun T : V →L[ℝ] V => T w) h).symm

/-- The frame at `g` on the lift of `w` is the derivative of the action of `g` at the origin. -/
theorem harrisBallFrame_harrisBallLift (g : G) (w : V) :
    harrisBallFrame g (harrisBallLift I d w : M) = fderiv ℝ (harrisBallMap g) (o : V) w := by
  have h := harrisBallFrame_mul g 1 (harrisBallLift I d w : M)
  rw [mul_one, harrisBallFrame_one_harrisBallLift, one_smul] at h
  exact h

/-! ## The section through the whole coordinate space -/

variable (I d) in
open scoped Classical in
/-- The section of the orbit map, extended by the identity outside the ball. -/
def harrisBallSectionAt (z : V) : G :=
  if h : z ∈ Ub then harrisBallSection I d ⟨z, h⟩ else 1

omit [Fintype I] in
theorem harrisBallSectionAt_of_mem {z : V} (hz : z ∈ Ub) :
    harrisBallSectionAt I d z = harrisBallSection I d ⟨z, hz⟩ := by
  simp only [harrisBallSectionAt, hz, dite_true]

omit [Fintype I] in
theorem harrisBallSectionAt_smul_origin {z : V} (hz : z ∈ Ub) :
    harrisBallSectionAt I d z • o = ⟨z, hz⟩ := by
  rw [harrisBallSectionAt_of_mem hz, harrisBallSection_smul_origin]

theorem contDiffOn_harrisBallSectionAt :
    ContDiffOn ℝ ∞ (fun z => v (harrisBallSectionAt I d z)) Ub :=
  (contDiffOn_harrisBallSectionMatrices (I := I) (d := d)).congr fun z hz => by
    rw [harrisBallSectionAt_of_mem hz, harrisUnitaryMatrix_harrisBallSection]

omit [Fintype I] in
/-- The section at `g · 0` differs from `g` by an element of the compact subgroup. -/
theorem harrisBallSectionAt_inv_mul_mem (g : G) :
    (harrisBallSectionAt I d (g • o).val)⁻¹ * g ∈ K := by
  rw [harrisUnitaryCompact_eq_ballStabilizer (I := I) (d := d), MulAction.mem_stabilizer_iff,
    mul_smul]
  have h : harrisBallSectionAt I d (g • o).val • o = g • o :=
    harrisBallSectionAt_smul_origin (g • o).property
  calc (harrisBallSectionAt I d (g • o).val)⁻¹ • g • o
      = (harrisBallSectionAt I d (g • o).val)⁻¹ • (harrisBallSectionAt I d (g • o).val • o) := by
        rw [h]
    _ = o := inv_smul_smul _ _

omit [Fintype I] in
theorem harrisBallMap_inv_harrisBallSectionAt {z : V} (hz : z ∈ Ub) :
    harrisBallMap (harrisBallSectionAt I d z)⁻¹ z = (o : V) := by
  have h1 : (harrisBallSectionAt I d z)⁻¹ • (⟨z, hz⟩ : HarrisNegativeBall r) = o := by
    rw [← harrisBallSectionAt_smul_origin (I := I) (d := d) hz]
    exact inv_smul_smul _ _
  exact (harrisBallMap_val _ ⟨z, hz⟩).trans (congrArg Subtype.val h1)

/-! ## The inverse frame -/

variable (I d) in
/-- The derivative at `z` of the action of the inverse of the section. For `z` in the ball it
inverts the frame at the section composed with the lift. -/
def harrisBallInverseFrame (z : V) : V →L[ℝ] V :=
  fderiv ℝ (harrisBallMap (harrisBallSectionAt I d z)⁻¹) z

/-- The frame at the section inverts the inverse frame. -/
theorem harrisBallFrame_harrisBallSectionAt_lift {z : V} (hz : z ∈ Ub) (u : V) :
    harrisBallFrame (harrisBallSectionAt I d z)
      (harrisBallLift I d (harrisBallInverseFrame I d z u) : M) = u := by
  rw [harrisBallFrame_harrisBallLift, harrisBallInverseFrame]
  have h2 := fderiv_harrisBallMap_inv_apply (harrisBallSectionAt I d z)⁻¹ hz u
  rw [inv_inv, harrisBallMap_inv_harrisBallSectionAt hz] at h2
  exact h2

/-- The inverse frame inverts the frame at the section. -/
theorem harrisBallInverseFrame_frame {z : V} (hz : z ∈ Ub) (u : V) :
    harrisBallInverseFrame I d z
      (harrisBallFrame (harrisBallSectionAt I d z) (harrisBallLift I d u : M)) = u := by
  rw [harrisBallFrame_harrisBallLift]
  have h1 : harrisBallMap (harrisBallSectionAt I d z) (o : V) = z := by
    rw [harrisBallMap_val, harrisBallSectionAt_smul_origin hz]
  have h2 := fderiv_harrisBallMap_inv_apply (harrisBallSectionAt I d z) (o).property u
  rw [h1] at h2
  exact h2

/-- Every tuple of tangent vectors at a point of the ball is a frame of a tuple of model
tangents at a group point over it. -/
theorem exists_harrisBallFrame_eq {q : ℕ} {z : V} (hz : z ∈ Ub) (w : Fin q → V) :
    ∃ (h : G) (y : Fin q → S), (h • o).val = z ∧
      (fun i => harrisBallFrame h (y i : M)) = w :=
  ⟨harrisBallSectionAt I d z, fun i => harrisBallLift I d (harrisBallInverseFrame I d z (w i)),
    congrArg Subtype.val (harrisBallSectionAt_smul_origin hz),
    funext fun i => harrisBallFrame_harrisBallSectionAt_lift hz (w i)⟩

variable (I d) in
/-- The lift as a continuous linear map into matrix tuples. -/
private def harrisBallLiftCLM : V →L[ℝ] M :=
  LinearMap.toContinuousLinearMap ((S : Submodule ℝ M).subtype ∘ₗ harrisBallLift I d)

variable (I d) in
/-- The frame at a matrix tuple composed with the lift. -/
private def harrisFrameLiftAt (a : M) : V →L[ℝ] V :=
  ((fderiv ℝ (harrisOrbitMap d) a).comp (ContinuousLinearMap.mul ℝ M a)).comp
    (harrisBallLiftCLM I d)

private theorem contDiffOn_harrisFrameLiftAt :
    ContDiffOn ℝ ∞ (harrisFrameLiftAt I d) (harrisOrbitDomain r I d) := by
  have h1 : ContDiffOn ℝ ∞ (fun a => fderiv ℝ (harrisOrbitMap (r := r) d) a)
      (harrisOrbitDomain r I d) :=
    contDiffOn_harrisOrbitMap.fderiv_of_isOpen isOpen_harrisOrbitDomain (by simp)
  have h2 : ContDiff ℝ ∞ (fun a : M => ContinuousLinearMap.mul ℝ M a) :=
    (ContinuousLinearMap.mul ℝ M).contDiff
  exact (h1.clm_comp h2.contDiffOn).clm_comp contDiffOn_const

/-- The inverse frame depends smoothly on the point of the ball. -/
theorem contDiffOn_harrisBallInverseFrame : ContDiffOn ℝ ∞ (harrisBallInverseFrame I d) Ub := by
  have hB : ContDiffOn ℝ ∞ (fun z => harrisFrameLiftAt I d (v (harrisBallSectionAt I d z))) Ub :=
    contDiffOn_harrisFrameLiftAt.comp contDiffOn_harrisBallSectionAt
      fun z _ => harrisUnitaryMatrix_mem_harrisOrbitDomain _
  have hE (z : V) (hz : z ∈ Ub) : ContinuousLinearMap.inverse
      (harrisFrameLiftAt I d (v (harrisBallSectionAt I d z))) = harrisBallInverseFrame I d z :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.equivOfInverse
      (harrisFrameLiftAt I d (v (harrisBallSectionAt I d z))) (harrisBallInverseFrame I d z)
      (fun u => harrisBallInverseFrame_frame hz u)
      (fun w => harrisBallFrame_harrisBallSectionAt_lift hz w))
  intro z hz
  let E : V ≃L[ℝ] V := ContinuousLinearEquiv.equivOfInverse
    (harrisFrameLiftAt I d (v (harrisBallSectionAt I d z))) (harrisBallInverseFrame I d z)
    (fun u => harrisBallInverseFrame_frame hz u)
    (fun w => harrisBallFrame_harrisBallSectionAt_lift hz w)
  have hinv : ContDiffAt ℝ ∞ (fun z' => ContinuousLinearMap.inverse
      (harrisFrameLiftAt I d (v (harrisBallSectionAt I d z')))) z :=
    (contDiffAt_map_inverse E).comp (g := ContinuousLinearMap.inverse) z
      (hB.contDiffAt ((isOpen_harrisNegativeBallSet r).mem_nhds hz))
  refine (hinv.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_harrisNegativeBallSet r).mem_nhds hz] with z' hz'
  exact (hE z' hz').symm

/-! ## Smooth functions on the group along smooth families -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d)}
  {ρ : Representation ℂ (HarrisUnitaryGroup (r + 1) I d) W}

/-- A function in the smooth induced module, followed by a linear map to a finite-dimensional
space, is smooth along every family of group points with smooth matrices. -/
theorem contDiffOn_comp_of_mem_harrisUnitarySmoothInduced {u : G → W}
    (hu : u ∈ harrisUnitarySmoothInduced Δ ρ) (Lf : W →ₗ[ℂ] F) {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] {Ω : Set D} (hΩ : IsOpen Ω) {γ : D → G}
    (hγ : ContDiffOn ℝ ∞ (fun p => v (γ p)) Ω) :
    ContDiffOn ℝ ∞ (fun p => Lf (u (γ p))) Ω := by
  let b := Module.finBasis ℂ F
  have h (j : Fin (Module.finrank ℂ F)) :
      ContDiffOn ℝ ∞ (fun p => (b.coord j ∘ₗ Lf) (u (γ p))) Ω :=
    contDiffOn_comp_of_contDiffAt_exp (f := fun g => (b.coord j ∘ₗ Lf) (u g))
      (fun x => hu.2 x (b.coord j ∘ₗ Lf)) hΩ hγ
  have he : (fun p => Lf (u (γ p))) = fun p => ∑ j, (b.coord j ∘ₗ Lf) (u (γ p)) • b j := by
    funext p
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply]
    exact (b.sum_repr _).symm
  rw [he]
  exact ContDiffOn.sum fun j _ => (h j).fun_smul contDiffOn_const

/-! ## The form of a cochain -/

variable (e : W ≃ₗ[ℂ] F)
  {ξ : HarrisUnitaryLieAlgebra (r + 1) I →ₗ⁅ℂ⁆ Module.End ℂ W} [Module.Finite ℂ W]
  (hξ : IsHarrisUnitaryDifferential ρ ξ)

local notation "Q" => harrisUnitarySmoothQuotient (r + 1) I d Δ

/-- Evaluation of the induced function of a tensor at a group point, transported to `F`. -/
def harrisInducedEval (g : G) : (Q ⊗[ℂ] W) →ₗ[ℂ] F :=
  (e : W →ₗ[ℂ] F) ∘ₗ (LinearMap.proj g) ∘ₗ (harrisUnitarySmoothInduced Δ ρ).subtype ∘ₗ
    harrisUnitaryTensorToInduced hξ

/-- The value at `z` of the form of an alternating map, as a real alternating map. -/
def harrisCochainFormAt {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)) (z : V) :
    V [⋀^Fin q]→ₗ[ℝ] F :=
  (alternatingRestrictScalars
      ((harrisInducedEval e hξ (harrisBallSectionAt I d z)).compAlternatingMap c)).compLinearMap
    (ι ∘ₗ harrisBallLift I d ∘ₗ (harrisBallInverseFrame I d z : V →ₗ[ℝ] V))

/-- The form on the ball attached to an alternating map on the complexified Lie algebra:
`z ↦ (w ↦ e(c(lift(Dφ_{s(z)⁻¹}(z) w))(s(z))))`, extended by zero outside the ball. -/
def harrisCochainForm {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)) :
    V → V [⋀^Fin q]→L[ℝ] F :=
  Set.indicator Ub (fun z => toContinuousAlternating (harrisCochainFormAt e hξ c z))

omit [FiniteDimensional ℂ F] in
theorem harrisCochainForm_apply {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)) {z : V}
    (hz : z ∈ Ub) (w : Fin q → V) :
    harrisCochainForm e hξ c z w = e ((harrisUnitaryTensorToInduced hξ
      (c fun i => ι (harrisBallLift I d (harrisBallInverseFrame I d z (w i))))).val
        (harrisBallSectionAt I d z)) := by
  rw [harrisCochainForm, indicator_of_mem hz]
  rfl

omit [FiniteDimensional ℂ F] in
theorem harrisCochainForm_of_not_mem {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)) {z : V}
    (hz : z ∉ Ub) : harrisCochainForm e hξ c z = 0 := by
  rw [harrisCochainForm, indicator_of_notMem hz]

/-- The form of an alternating map is smooth on the ball. -/
theorem contDiffOn_harrisCochainForm {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)) :
    ContDiffOn ℝ ∞ (harrisCochainForm e hξ c) Ub := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  refine contDiffOn_continuousAlternatingMap_of_apply fun w => ?_
  let b := Module.finBasis ℝ V
  have hform : ∀ z ∈ Ub, harrisCochainForm e hξ c z w =
      ∑ t : Fin q → Fin (Module.finrank ℝ V),
        (∏ i, b.repr (harrisBallInverseFrame I d z (w i)) (t i)) •
          e ((harrisUnitaryTensorToInduced hξ
            (c fun i => ι (harrisBallLift I d (b (t i))))).val (harrisBallSectionAt I d z)) := by
    intro z hz
    rw [harrisCochainForm, indicator_of_mem hz]
    exact multilinear_eq_sum_basis ((alternatingRestrictScalars
      ((harrisInducedEval e hξ (harrisBallSectionAt I d z)).compAlternatingMap c)).toMultilinearMap.compLinearMap
        fun _ => ι ∘ₗ harrisBallLift I d) b (fun i => harrisBallInverseFrame I d z (w i))
  refine (ContDiffOn.sum fun t _ => ?_).congr hform
  refine ContDiffOn.fun_smul (contDiffOn_prod fun i _ => ?_) ?_
  · have hA : ContDiffOn ℝ ∞ (fun z => harrisBallInverseFrame I d z (w i)) Ub :=
      contDiffOn_harrisBallInverseFrame.clm_apply contDiffOn_const
    exact (LinearMap.toContinuousLinearMap (b.coord (t i))).contDiff.comp_contDiffOn hA
  · exact contDiffOn_comp_of_mem_harrisUnitarySmoothInduced
      (harrisUnitaryTensorToInduced hξ (c fun i => ι (harrisBallLift I d (b (t i))))).property
      (e : W →ₗ[ℂ] F) (isOpen_harrisNegativeBallSet r) contDiffOn_harrisBallSectionAt

/-- The difference between a model tangent and the lift of its frame at the identity lies in
the compact Lie algebra. -/
theorem harrisBallLift_frame_sub_mem (X : S) :
    ι (harrisBallLift I d (harrisBallFrame (1 : G) (X : M))) - ι X ∈
      harrisUnitaryCompactLie (r + 1) I d := by
  rw [mem_harrisUnitaryCompactLie_iff, Nat.add_sub_cancel]
  have h := harrisBallLift_sub_commute (I := I) (d := d) X.property
  have he : (ι (harrisBallLift I d (harrisBallFrame (1 : G) (X : M))) - ι X).matrices d =
      -(((X : M) - (harrisBallLift I d (harrisBallFrame (1 : G) (X : M)) : M)) d) := by
    change ((harrisBallLift I d (harrisBallFrame (1 : G) (X : M)) : M) - (X : M)) d = _
    rw [← Pi.neg_apply, neg_sub]
  rw [he, neg_mul, mul_neg, h]

variable {e hξ}

omit [FiniteDimensional ℂ F] in
/-- On frames at any group point, the form of a cochain recovers the induced function of the
cochain. -/
theorem harrisCochainForm_frame {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc0 : ∀ (x : Fin q → L) (i : Fin q), x i ∈ harrisUnitaryCompactLie (r + 1) I d → c x = 0)
    (hcK : ∀ k ∈ K, ∀ x : Fin q → L,
      c (fun i => HarrisUnitaryGroup.adjoint (r + 1) I d k (x i)) =
        ((harrisUnitarySmoothRightAction (r + 1) I d Δ).tprod ρ) k (c x))
    (g : G) (y : Fin q → S) :
    harrisCochainForm e hξ c (g • o).val (fun i => harrisBallFrame g (y i : M)) =
      e ((harrisUnitaryTensorToInduced hξ (c fun i => ι (y i))).val g) := by
  obtain ⟨h, hh⟩ : ∃ h, harrisBallSectionAt I d (g • o).val = h := ⟨_, rfl⟩
  have hk : h⁻¹ * g ∈ K := hh ▸ harrisBallSectionAt_inv_mul_mem g
  rw [harrisCochainForm_apply e hξ c (g • o).property, hh]
  have hx : ∀ i, ι (harrisBallLift I d (harrisBallInverseFrame I d (g • o).val
      (harrisBallFrame g (y i : M)))) - ι (harrisUnitaryLieModelAd (h⁻¹ * g) (y i)) ∈
        (harrisUnitaryCompactLie (r + 1) I d : Set L) := by
    intro i
    have hA : harrisBallInverseFrame I d (g • o).val (harrisBallFrame g (y i : M)) =
        harrisBallFrame (1 : G) (harrisUnitaryLieModelAd (h⁻¹ * g) (y i) : M) := by
      rw [coe_harrisUnitaryLieModelAd, ← harrisBallFrame_mul_compact 1 hk, one_mul,
        harrisBallFrame_mul, harrisBallInverseFrame, hh]
    rw [hA]
    exact harrisBallLift_frame_sub_mem _
  have hc : (c fun i => ι (harrisBallLift I d (harrisBallInverseFrame I d (g • o).val
      (harrisBallFrame g (y i : M))))) =
      c fun i => ι (harrisUnitaryLieModelAd (h⁻¹ * g) (y i)) :=
    alternating_eq_of_sub_mem c (k := (harrisUnitaryCompactLie (r + 1) I d : Set L)) hc0 hx
  refine (congrArg (fun t => e ((harrisUnitaryTensorToInduced hξ t).val h)) hc).trans ?_
  change e ((harrisUnitaryTensorToInduced hξ (c fun i =>
    HarrisUnitaryGroup.adjoint (r + 1) I d (h⁻¹ * g) (ι (y i)))).val h) = _
  rw [hcK _ hk (fun i => ι (y i)), harrisUnitaryTensorToInduced_rightTranslate,
    mul_inv_cancel_left]

/-- The form of a cochain is a smooth invariant form. -/
theorem harrisCochainForm_mem {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc0 : ∀ (x : Fin q → L) (i : Fin q), x i ∈ harrisUnitaryCompactLie (r + 1) I d → c x = 0)
    (hcK : ∀ k ∈ K, ∀ x : Fin q → L,
      c (fun i => HarrisUnitaryGroup.adjoint (r + 1) I d k (x i)) =
        ((harrisUnitarySmoothRightAction (r + 1) I d Δ).tprod ρ) k (c x)) :
    harrisCochainForm e hξ c ∈ harrisInvariantForms Δ ρ e q := by
  refine ⟨contDiffOn_harrisCochainForm e hξ c, fun δ z hz w => ?_⟩
  have key (h : G) (y : Fin q → S) :
      e.symm (harrisCochainForm e hξ c ((δ.val * h) • o).val
        (fun i => harrisBallFrame (δ.val * h) (y i : M))) =
      ρ δ.val (e.symm (harrisCochainForm e hξ c (h • o).val
        (fun i => harrisBallFrame h (y i : M)))) := by
    rw [harrisCochainForm_frame hc0 hcK, harrisCochainForm_frame hc0 hcK, e.symm_apply_apply,
      e.symm_apply_apply]
    exact (harrisUnitaryTensorToInduced hξ (c fun i => ι (y i))).property.1 δ h
  obtain ⟨h, y, rfl, rfl⟩ := exists_harrisBallFrame_eq (I := I) (d := d) hz w
  have h1 : harrisBallMap δ.val (h • o).val = ((δ.val * h) • o).val := by
    rw [mul_smul]
    rfl
  have h2 : (fun i => fderiv ℝ (harrisBallMap δ.val) (h • o).val (harrisBallFrame h (y i : M))) =
      fun i => harrisBallFrame (δ.val * h) (y i : M) :=
    funext fun i => (harrisBallFrame_mul _ _ _).symm
  rw [h1, h2]
  exact key h y

/-- The form of a cochain vanishes outside the ball. -/
theorem harrisCochainForm_mem_smoothSections {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)) :
    harrisCochainForm e hξ c ∈ smoothSections Ub (V [⋀^Fin q]→L[ℝ] F) :=
  ⟨contDiffOn_harrisCochainForm e hξ c, fun _ hz => harrisCochainForm_of_not_mem e hξ c hz⟩

/-- The cochain of the form of a cochain is the cochain itself. -/
theorem harrisFormCochain_harrisCochainForm {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc0 : ∀ (x : Fin q → L) (i : Fin q), x i ∈ harrisUnitaryCompactLie (r + 1) I d → c x = 0)
    (hcK : ∀ k ∈ K, ∀ x : Fin q → L,
      c (fun i => HarrisUnitaryGroup.adjoint (r + 1) I d k (x i)) =
        ((harrisUnitarySmoothRightAction (r + 1) I d Δ).tprod ρ) k (c x)) :
    harrisFormCochain Δ e hξ q ⟨harrisCochainForm e hξ c, harrisCochainForm_mem hc0 hcK⟩ = c := by
  refine (RF).alternating_ext (N' := Q ⊗[ℂ] W) fun y => ?_
  refine harrisUnitaryTensorToInduced_ext hξ fun g => ?_
  refine (harrisUnitaryTensorToInduced_harrisFormCochain_incl hξ _ y g).trans ?_
  change e.symm (harrisCochainForm e hξ c (g • o).val (fun i => harrisBallFrame g (y i : M))) = _
  rw [harrisCochainForm_frame hc0 hcK, e.symm_apply_apply]
  rfl

/-- An invariant form whose cochain vanishes vanishes on the ball. -/
theorem apply_eq_zero_of_harrisFormCochain_eq_zero {q : ℕ} (α : harrisInvariantForms Δ ρ e q)
    (hα : harrisFormCochain Δ e hξ q α = 0) {z : V} (hz : z ∈ Ub) : α.1 z = 0 := by
  ext w
  obtain ⟨h, y, rfl, rfl⟩ := exists_harrisBallFrame_eq (I := I) (d := d) hz w
  have h1 := harrisUnitaryTensorToInduced_harrisFormCochain_incl hξ α y h
  rw [hα, _root_.zero_apply, map_zero] at h1
  have h2 : e.symm (α.1 (h • o).val (fun i => harrisBallFrame h (y i : M))) = 0 := h1.symm
  rw [LinearEquiv.map_eq_zero_iff] at h2
  exact h2

end Langlands.Shimura
