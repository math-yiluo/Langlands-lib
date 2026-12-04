import Langlands.Shimura.Unitary.HarrisUnitaryLieModel

/-!
# Exponential charts of the norm-one group

For a point `x` of the norm-one group, `harrisUnitaryLogAt x` is a smooth map, with values in
the real Lie model, on the open set `harrisUnitaryChartDomain x` of ambient matrix tuples
(`contDiffOn_harrisUnitaryLogAt`). It inverts `Y ↦ exp(Y) x` on group points of this domain:
`exp(harrisUnitaryLogAt x g) x = g` for every group point `g` in the domain
(`harrisUnitaryExp_logAt_mul`). The domain also contains ambient tuples that are not group
points, and there the identity need not hold.

A function `f` on the group is smooth in the exponential charts when `Y ↦ f(exp(Y) x)` is
smooth at `0` for every `x`. Such a function composed with a family of group elements whose
matrices depend smoothly on a parameter is smooth in the parameter
(`contDiffOn_comp_of_contDiffAt_exp`).
-/

noncomputable section

open Filter NormedSpace Set
open scoped ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryExp n I d
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "hG" => (isExpLieAlgebra_of_isClosed G (isClosed_harrisUnitaryGroup n I d))

/-- Continuous real-linear endomorphisms, with the topology coming from the norm. -/
private abbrev NormedEnd (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] : Type := N →L[ℝ] N

private def ambientRightMul (Y : M) : NormedEnd M := (ContinuousLinearMap.mul ℝ M).flip Y

omit [DecidableEq I] in
private theorem ambientRightMul_apply (Y A : M) : ambientRightMul Y A = A * Y := rfl

/-- The ambient tuples `a` with `a x⁻¹` in the exponential neighbourhood of the identity. -/
def harrisUnitaryChartDomain (x : G) : Set M := (fun a : M => a * v x⁻¹) ⁻¹' (hG).nhdOne

/-- The exponential chart at `x`: the projected logarithm of `a x⁻¹`. -/
def harrisUnitaryLogAt (x : G) (a : M) : S :=
  subspaceProj S ((expPartialHomeomorph M).symm (a * v x⁻¹))

theorem isOpen_harrisUnitaryChartDomain (x : G) : IsOpen (harrisUnitaryChartDomain x) :=
  (hG).isOpen_nhdOne.preimage (ambientRightMul (v x⁻¹)).continuous

theorem mem_harrisUnitaryChartDomain (x : G) : v x ∈ harrisUnitaryChartDomain x := by
  change v x * v x⁻¹ ∈ (hG).nhdOne
  rw [show v x * v x⁻¹ = 1 from Units.mul_inv x.val]
  exact (hG).one_mem_nhdOne

theorem harrisUnitaryLogAt_self (x : G) : harrisUnitaryLogAt x (v x) = 0 := by
  unfold harrisUnitaryLogAt
  rw [show v x * v x⁻¹ = 1 from Units.mul_inv x.val, expPartialHomeomorph_symm_one, map_zero]

theorem contDiffOn_harrisUnitaryLogAt (x : G) :
    ContDiffOn ℝ ∞ (harrisUnitaryLogAt x) (harrisUnitaryChartDomain x) :=
  (subspaceProj S).contDiff.comp_contDiffOn
    ((contDiffOn_expPartialHomeomorph_symm M).comp (ambientRightMul (v x⁻¹)).contDiff.contDiffOn
      fun _ ha => (hG).nhdOne_subset_target ha)

/-- The chart at `x` inverts `Y ↦ exp(Y) x` on group points of the chart domain. -/
theorem harrisUnitaryExp_logAt_mul (x g : G) (hg : v g ∈ harrisUnitaryChartDomain x) :
    E (harrisUnitaryLogAt x (v g)) * x = g := by
  change v (g * x⁻¹) ∈ (hG).nhdOne at hg
  have h : E (harrisUnitaryLogAt x (v g)) = g * x⁻¹ := by
    apply Subtype.ext
    apply Units.ext
    change v (E (harrisUnitaryLogAt x (v g))) = v (g * x⁻¹)
    rw [harrisUnitaryMatrix_exp]
    change exp (↑(subspaceProj S ((expPartialHomeomorph M).symm (v (g * x⁻¹)))) : M) =
      v (g * x⁻¹)
    rw [subspaceProj_of_mem ((hG).symm_mem_lie hg)]
    exact (hG).exp_symm hg
  rw [h, inv_mul_cancel_right]

/-- The matrices of the right-translated exponential curve depend smoothly on the tangent. -/
theorem contDiff_harrisUnitaryMatrix_exp_mul (x : G) :
    ContDiff ℝ ∞ (fun Y : S => v (E Y * x)) := by
  change ContDiff ℝ ∞ (fun Y : S => exp (Y : M) * v x)
  exact ((contDiff_exp M).comp (S : Submodule ℝ M).subtypeL.contDiff).mul contDiff_const

/-- A function on the group that is smooth at `0` in every exponential chart is smooth along
every family of group points whose matrices depend smoothly on a parameter. -/
theorem contDiffOn_comp_of_contDiffAt_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} (hf : ∀ x : G, ContDiffAt ℝ ∞ (fun Y : S => f (E Y * x)) 0)
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {Ω : Set D} (hΩ : IsOpen Ω)
    {γ : D → G} (hγ : ContDiffOn ℝ ∞ (fun p => v (γ p)) Ω) :
    ContDiffOn ℝ ∞ (fun p => f (γ p)) Ω := by
  intro p hp
  let x := γ p
  have hlog := (contDiffOn_harrisUnitaryLogAt x).contDiffAt
    ((isOpen_harrisUnitaryChartDomain x).mem_nhds (mem_harrisUnitaryChartDomain x))
  have hfx : ContDiffAt ℝ ∞ (fun Y : S => f (E Y * x)) (harrisUnitaryLogAt x (v x)) := by
    rw [harrisUnitaryLogAt_self]
    exact hf x
  have hext : ContDiffAt ℝ ∞ (fun a : M => f (E (harrisUnitaryLogAt x a) * x)) (v x) :=
    hfx.fun_comp (v x) hlog
  have hγp : ContDiffAt ℝ ∞ (fun p => v (γ p)) p := hγ.contDiffAt (hΩ.mem_nhds hp)
  have hcomp := hext.fun_comp p hγp
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hγp.continuousAt.preimage_mem_nhds
    ((isOpen_harrisUnitaryChartDomain x).mem_nhds (mem_harrisUnitaryChartDomain x))] with p' hp'
  exact congrArg f (harrisUnitaryExp_logAt_mul x (γ p') hp').symm

end Langlands.Shimura
