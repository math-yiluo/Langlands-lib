import Langlands.Shimura.Unitary.HarrisUnitaryChart
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Analytic.Constructions

/-!
# The Cayley chart of the norm-one group

The Cayley transform `Y ↦ (1 + Y)(1 - Y)⁻¹` maps the points `Y` of the real Lie model with
`1 - Y` invertible into the norm-one group, with inverse `g ↦ 1 - 2 (g + 1)⁻¹` on the group
points with `g + 1` invertible. In Euclidean coordinates on the Lie model this gives a chart
around the identity in which the left-invariant vector field of `X` is the polynomial field
`Y ↦ ½ (1 + Y) X (1 - Y)`. See `HarrisUnitaryCayleyChart.md`.
-/

noncomputable section

open Filter NormedSpace Set
open scoped ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

section Cayley

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The Cayley transform `Y ↦ (1 + Y)(1 - Y)⁻¹`, with `Ring.inverse` as the inverse. -/
def cayleyTransform (Y : R) : R := (1 + Y) * Ring.inverse (1 - Y)

/-- The inverse Cayley transform `g ↦ 1 - 2 (g + 1)⁻¹`, which is `(g - 1)(g + 1)⁻¹` when
`g + 1` is invertible. -/
def cayleyInverse (g : R) : R := 1 - (2 : ℝ) • Ring.inverse (g + 1)

omit [Algebra ℝ R] in
theorem isUnit_and_inverse_eq_of_mul_eq_one {a b : R} (h1 : a * b = 1) (h2 : b * a = 1) :
    IsUnit a ∧ Ring.inverse a = b :=
  ⟨⟨⟨a, b, h1, h2⟩, rfl⟩, Ring.inverse_unit ⟨a, b, h1, h2⟩⟩

theorem half_smul_one_add_one : (1 / 2 : ℝ) • ((1 : R) + 1) = 1 := by
  rw [← two_smul ℝ (1 : R), smul_smul]
  norm_num

theorem isUnit_one_add_one : IsUnit ((1 : R) + 1) :=
  (isUnit_and_inverse_eq_of_mul_eq_one (b := (1 / 2 : ℝ) • (1 : R))
    (by rw [mul_smul_comm, mul_one, half_smul_one_add_one])
    (by rw [smul_mul_assoc, one_mul, half_smul_one_add_one])).1

/-- For `1 - Y` invertible, `C + 1` is invertible with inverse `½ (1 - Y)`, where `C` is the
Cayley transform of `Y`. -/
theorem cayleyTransform_add_one {Y : R} (h : IsUnit (1 - Y)) :
    IsUnit (cayleyTransform Y + 1) ∧
      Ring.inverse (cayleyTransform Y + 1) = (1 / 2 : ℝ) • (1 - Y) := by
  have hA : (1 - Y) * Ring.inverse (1 - Y) = 1 := Ring.mul_inverse_cancel _ h
  have hA' : Ring.inverse (1 - Y) * (1 - Y) = 1 := Ring.inverse_mul_cancel _ h
  have hcomm : (1 - Y) * (1 + Y) = (1 + Y) * (1 - Y) := by noncomm_ring
  have hsum : (1 + Y) + (1 - Y) = (1 : R) + 1 := by abel
  apply isUnit_and_inverse_eq_of_mul_eq_one
  · rw [cayleyTransform, mul_smul_comm, add_mul, mul_assoc, hA', mul_one, one_mul, hsum,
      half_smul_one_add_one]
  · rw [cayleyTransform, smul_mul_assoc, mul_add, ← mul_assoc, hcomm, mul_assoc, hA, mul_one,
      mul_one, hsum, half_smul_one_add_one]

theorem cayleyInverse_cayleyTransform {Y : R} (h : IsUnit (1 - Y)) :
    cayleyInverse (cayleyTransform Y) = Y := by
  rw [cayleyInverse, (cayleyTransform_add_one h).2, smul_smul]
  norm_num

/-- For `g + 1` invertible, `1 - Z` is invertible with inverse `½ (g + 1)`, where `Z` is the
inverse Cayley transform of `g`. -/
theorem isUnit_one_sub_cayleyInverse {g : R} (h : IsUnit (g + 1)) :
    IsUnit (1 - cayleyInverse g) ∧
      Ring.inverse (1 - cayleyInverse g) = (1 / 2 : ℝ) • (g + 1) := by
  have hQ : (g + 1) * Ring.inverse (g + 1) = 1 := Ring.mul_inverse_cancel _ h
  have hQ' : Ring.inverse (g + 1) * (g + 1) = 1 := Ring.inverse_mul_cancel _ h
  have h1 : 1 - cayleyInverse g = (2 : ℝ) • Ring.inverse (g + 1) := by
    simp [cayleyInverse]
  rw [h1]
  apply isUnit_and_inverse_eq_of_mul_eq_one
  · rw [smul_mul_assoc, mul_smul_comm, hQ', smul_smul]
    norm_num
  · rw [smul_mul_assoc, mul_smul_comm, hQ, smul_smul]
    norm_num

theorem cayleyTransform_cayleyInverse {g : R} (h : IsUnit (g + 1)) :
    cayleyTransform (cayleyInverse g) = g := by
  have hQ' : Ring.inverse (g + 1) * (g + 1) = 1 := Ring.inverse_mul_cancel _ h
  rw [cayleyTransform, (isUnit_one_sub_cayleyInverse h).2, cayleyInverse, mul_smul_comm,
    add_mul, sub_mul, smul_mul_assoc, hQ', one_mul]
  have e : (1 / 2 : ℝ) • ((g + 1) + ((g + 1) - (2 : ℝ) • (1 : R))) = g := by
    rw [two_smul, smul_add, smul_sub, ← add_sub_assoc, ← smul_add]
    have : (g + 1) + (g + 1) = (1 + 1 : R) * (g + 1) := by noncomm_ring
    rw [this, ← smul_mul_assoc, half_smul_one_add_one, one_mul]
    abel
  exact e

variable (σ : AlgebraInvolution ℝ R)

/-- An algebra involution maps units to units and commutes with inversion. -/
theorem AlgebraInvolution.isUnit_and_inverse {a : R} (h : IsUnit a) :
    IsUnit (σ a) ∧ Ring.inverse (σ a) = σ (Ring.inverse a) := by
  have h1 := Ring.mul_inverse_cancel a h
  have h2 := Ring.inverse_mul_cancel a h
  exact isUnit_and_inverse_eq_of_mul_eq_one
    (by rw [← (σ).apply_mul, h2, (σ).apply_one]) (by rw [← (σ).apply_mul, h1, (σ).apply_one])

private theorem AlgebraInvolution.apply_sub (a b : R) : σ (a - b) = σ a - σ b :=
  (σ).linear.map_sub a b

/-- The Cayley transform of a skew element `Y` with `1 - Y` invertible is unitary. -/
theorem cayleyTransform_mul_involution {Y : R} (hY : σ Y = -Y) (h : IsUnit (1 - Y)) :
    cayleyTransform Y * σ (cayleyTransform Y) = 1 ∧
      σ (cayleyTransform Y) * cayleyTransform Y = 1 := by
  have hA : (1 - Y) * Ring.inverse (1 - Y) = 1 := Ring.mul_inverse_cancel _ h
  have hA' : Ring.inverse (1 - Y) * (1 - Y) = 1 := Ring.inverse_mul_cancel _ h
  have hσA : σ (1 - Y) = 1 + Y := by
    rw [AlgebraInvolution.apply_sub, (σ).apply_one, hY, sub_neg_eq_add]
  have hσB : σ (1 + Y) = 1 - Y := by
    rw [(σ).apply_add, (σ).apply_one, hY, ← sub_eq_add_neg]
  obtain ⟨hB, hBinv⟩ := (σ).isUnit_and_inverse h
  rw [hσA] at hB hBinv
  have hB1 : (1 + Y) * Ring.inverse (1 + Y) = 1 := Ring.mul_inverse_cancel _ hB
  have hB1' : Ring.inverse (1 + Y) * (1 + Y) = 1 := Ring.inverse_mul_cancel _ hB
  have hcomm : (1 - Y) * (1 + Y) = (1 + Y) * (1 - Y) := by noncomm_ring
  -- `A⁻¹` commutes with `B`.
  have hAB : Ring.inverse (1 - Y) * (1 + Y) = (1 + Y) * Ring.inverse (1 - Y) := by
    calc Ring.inverse (1 - Y) * (1 + Y)
        = Ring.inverse (1 - Y) * (1 + Y) * ((1 - Y) * Ring.inverse (1 - Y)) := by
          rw [hA, mul_one]
      _ = Ring.inverse (1 - Y) * ((1 + Y) * (1 - Y)) * Ring.inverse (1 - Y) := by
          simp only [mul_assoc]
      _ = Ring.inverse (1 - Y) * ((1 - Y) * (1 + Y)) * Ring.inverse (1 - Y) := by rw [hcomm]
      _ = (1 + Y) * Ring.inverse (1 - Y) := by
          rw [← mul_assoc, hA', one_mul]
  have hσC : σ (cayleyTransform Y) = Ring.inverse (1 + Y) * (1 - Y) := by
    rw [cayleyTransform, (σ).apply_mul, hσB, ← hBinv]
  rw [hσC, cayleyTransform]
  constructor
  · rw [← hAB, mul_assoc, ← mul_assoc (1 + Y), hB1, one_mul, hA']
  · calc Ring.inverse (1 + Y) * (1 - Y) * ((1 + Y) * Ring.inverse (1 - Y))
        = Ring.inverse (1 + Y) * ((1 - Y) * (1 + Y)) * Ring.inverse (1 - Y) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hcomm, ← mul_assoc, hB1', one_mul, hA]

/-- The inverse Cayley transform of a unitary element with `g + 1` invertible is skew. -/
theorem involution_cayleyInverse {g : R} (hg : g * σ g = 1) (hg' : σ g * g = 1)
    (h : IsUnit (g + 1)) : σ (cayleyInverse g) = -cayleyInverse g := by
  have hQ : (g + 1) * Ring.inverse (g + 1) = 1 := Ring.mul_inverse_cancel _ h
  have hQ' : Ring.inverse (g + 1) * (g + 1) = 1 := Ring.inverse_mul_cancel _ h
  have hgQ : g * Ring.inverse (g + 1) = 1 - Ring.inverse (g + 1) :=
    eq_sub_of_add_eq (by have := hQ; rwa [add_mul, one_mul] at this)
  have hQg : Ring.inverse (g + 1) * g = 1 - Ring.inverse (g + 1) :=
    eq_sub_of_add_eq (by have := hQ'; rwa [mul_add, mul_one] at this)
  obtain ⟨-, hinv⟩ := (σ).isUnit_and_inverse h
  have hσ1 : σ (g + 1) = σ g + 1 := by rw [(σ).apply_add, (σ).apply_one]
  have hval : Ring.inverse (σ g + 1) = 1 - Ring.inverse (g + 1) := by
    refine (isUnit_and_inverse_eq_of_mul_eq_one ?_ ?_).2
    · rw [← hgQ, ← mul_assoc, add_mul, hg', one_mul, add_comm 1 g, hQ]
    · rw [← hQg, mul_assoc, mul_add, hg, mul_one, add_comm 1 g, hQ']
  rw [hσ1, hval] at hinv
  rw [cayleyInverse, AlgebraInvolution.apply_sub, (σ).apply_one, (σ).apply_smul, ← hinv]
  rw [smul_sub, two_smul ℝ (1 : R)]
  abel

end Cayley

section CayleyAnalytic

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The inverse Cayley transform is analytic where `g + 1` is invertible. -/
theorem analyticAt_cayleyInverse {g : R} (h : IsUnit (g + 1)) :
    AnalyticAt ℝ cayleyInverse g := by
  have hinv : AnalyticAt ℝ Ring.inverse (g + 1) := by
    have := analyticAt_inverse (𝕜 := ℝ) h.unit
    rwa [h.unit_spec] at this
  have hf : AnalyticAt ℝ (fun x : R => x + 1) g := analyticAt_id.add analyticAt_const
  have hc : AnalyticAt ℝ (fun x : R => Ring.inverse (x + 1)) g :=
    AnalyticAt.comp (g := Ring.inverse) (f := fun x : R => x + 1) hinv hf
  exact analyticAt_const.sub ((analyticAt_const (v := (2 : ℝ))).smul hc)

/-- The Cayley transform is analytic where `1 - Y` is invertible. -/
theorem analyticAt_cayleyTransform {Y : R} (h : IsUnit (1 - Y)) :
    AnalyticAt ℝ cayleyTransform Y := by
  have hinv : AnalyticAt ℝ Ring.inverse (1 - Y) := by
    have := analyticAt_inverse (𝕜 := ℝ) h.unit
    rwa [h.unit_spec] at this
  have hf : AnalyticAt ℝ (fun x : R => 1 - x) Y := analyticAt_const.sub analyticAt_id
  have hc : AnalyticAt ℝ (fun x : R => Ring.inverse (1 - x)) Y := hinv.comp hf
  exact (analyticAt_const.add analyticAt_id).mul hc

/-- **Left translation in Cayley coordinates.** The inverse Cayley transform of
`C exp(t X)`, where `C` is the Cayley transform of `Y`, has derivative `½ (1 + Y) X (1 - Y)`
at `t = 0`. -/
theorem hasDerivAt_cayleyInverse_mul_exp {Y : R} (h : IsUnit (1 - Y)) (X : R) :
    HasDerivAt (fun t : ℝ => cayleyInverse (cayleyTransform Y * exp (t • X)))
      ((1 / 2 : ℝ) • ((1 + Y) * X * (1 - Y))) 0 := by
  obtain ⟨hu, hinv⟩ := cayleyTransform_add_one h
  have hA : (1 - Y) * Ring.inverse (1 - Y) = 1 := Ring.mul_inverse_cancel _ h
  have hcomm : (1 - Y) * (1 + Y) = (1 + Y) * (1 - Y) := by noncomm_ring
  set C := cayleyTransform Y with hC
  have hexp : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hg : HasDerivAt (fun t : ℝ => C * exp (t • X) + 1) (C * X) 0 :=
    (hexp.const_mul C).add_const 1
  have hD : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (C + 1)) (Ring.inverse (C + 1)))
      (C + 1) := by
    have := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
    rwa [← Ring.inverse_unit, hu.unit_spec] at this
  have hcomp := hD.comp_hasDerivAt_of_eq (0 : ℝ) hg (by simp)
  have hfin := (hcomp.const_smul (2 : ℝ)).const_sub 1
  have hAC : (1 - Y) * C = 1 + Y := by
    rw [hC, cayleyTransform, ← mul_assoc, hcomm, mul_assoc, hA, mul_one]
  convert hfin using 1
  · funext t
    simp only [cayleyInverse, Pi.smul_apply, Function.comp_apply]
  rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinv, smul_neg,
    neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, smul_smul,
    ← mul_assoc (1 - Y) C X, hAC]
  norm_num

end CayleyAnalytic

section Harris

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryExp n I d
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "Fc" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))

variable (n I d) in
/-- Euclidean coordinates on the real Lie model. -/
abbrev harrisLieCoord : S ≃L[ℝ] Fc := toEuclidean

variable (n I d) in
/-- The ambient tuple of the point of the real Lie model with Euclidean coordinates `x`. -/
def harrisCayleyParam (x : Fc) : M := (((harrisLieCoord n I d).symm x : S) : M)

theorem harrisCayleyParam_skew (x : Fc) :
    σ (harrisCayleyParam n I d x) = -harrisCayleyParam n I d x :=
  mem_harrisUnitaryLieModel_iff.mp ((harrisLieCoord n I d).symm x).2

variable (n I d) in
/-- The Euclidean coordinates `x` whose parameter `Y` has `1 - Y` invertible. -/
def harrisCayleyDomain : Set Fc := {x | IsUnit (1 - harrisCayleyParam n I d x)}

theorem isOpen_harrisCayleyDomain : IsOpen (harrisCayleyDomain n I d) :=
  Units.isOpen.preimage (continuous_const.sub
    (continuous_subtype_val.comp (harrisLieCoord n I d).symm.continuous))

theorem zero_mem_harrisCayleyDomain : (0 : Fc) ∈ harrisCayleyDomain n I d := by
  simp [harrisCayleyDomain, harrisCayleyParam]

variable (n I d) in
open Classical in
/-- The Cayley chart: the group point `(1 + Y)(1 - Y)⁻¹` for the parameter `Y` of `x` (and the
identity outside the chart domain). -/
def harrisCayleyPoint (x : Fc) : G :=
  if h : IsUnit (cayleyTransform (harrisCayleyParam n I d x)) ∧
      cayleyTransform (harrisCayleyParam n I d x) *
        σ (cayleyTransform (harrisCayleyParam n I d x)) = 1 then
    ⟨h.1.unit, ((σ).mem_unitary_iff _).2 (by rw [h.1.unit_spec]; exact h.2)⟩
  else 1

theorem harrisUnitaryMatrix_harrisCayleyPoint {x : Fc} (hx : x ∈ harrisCayleyDomain n I d) :
    v (harrisCayleyPoint n I d x) = cayleyTransform (harrisCayleyParam n I d x) := by
  obtain ⟨h1, h2⟩ := cayleyTransform_mul_involution σ (harrisCayleyParam_skew x) hx
  have hu : IsUnit (cayleyTransform (harrisCayleyParam n I d x)) := ⟨⟨_, _, h1, h2⟩, rfl⟩
  rw [harrisCayleyPoint, dite_eq_left ⟨hu, h1⟩]
  exact hu.unit_spec

theorem isUnit_harrisUnitaryMatrix_harrisCayleyPoint_add_one {x : Fc}
    (hx : x ∈ harrisCayleyDomain n I d) : IsUnit (v (harrisCayleyPoint n I d x) + 1) := by
  rw [harrisUnitaryMatrix_harrisCayleyPoint hx]
  exact (cayleyTransform_add_one hx).1

theorem harrisCayleyPoint_zero : harrisCayleyPoint n I d 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change v (harrisCayleyPoint n I d 0) = 1
  rw [harrisUnitaryMatrix_harrisCayleyPoint zero_mem_harrisCayleyDomain]
  simp [harrisCayleyParam, cayleyTransform]

omit [Fintype I] in
theorem harrisUnitaryMatrix_mul_involution (g : G) : v g * σ (v g) = 1 ∧ σ (v g) * v g = 1 := by
  have h1 : v g * σ (v g) = 1 := ((σ).mem_unitary_iff g.val).mp g.property
  have h2 : ((g.val⁻¹ : Mˣ) : M) = σ (v g) := Units.inv_eq_of_mul_eq_one_right h1
  exact ⟨h1, by rw [← h2]; exact g.val.inv_mul⟩

variable (n I d) in
/-- Cayley coordinates of a group point: the coordinates of `1 - 2 (g + 1)⁻¹`. -/
def harrisCayleyCoord (g : G) : Fc := harrisLieCoord n I d (subspaceProj S (cayleyInverse (v g)))

theorem harrisCayleyParam_coord {g : G} (hg : IsUnit (v g + 1)) :
    harrisCayleyParam n I d (harrisCayleyCoord n I d g) = cayleyInverse (v g) := by
  obtain ⟨h1, h2⟩ := harrisUnitaryMatrix_mul_involution g
  have hmem : cayleyInverse (v g) ∈ S :=
    mem_harrisUnitaryLieModel_iff.mpr (involution_cayleyInverse σ h1 h2 hg)
  simp only [harrisCayleyParam, harrisCayleyCoord, ContinuousLinearEquiv.symm_apply_apply]
  exact subspaceProj_of_mem hmem

theorem harrisCayleyCoord_mem {g : G} (hg : IsUnit (v g + 1)) :
    harrisCayleyCoord n I d g ∈ harrisCayleyDomain n I d := by
  change IsUnit (1 - harrisCayleyParam n I d (harrisCayleyCoord n I d g))
  rw [harrisCayleyParam_coord hg]
  exact (isUnit_one_sub_cayleyInverse hg).1

theorem harrisCayleyPoint_coord {g : G} (hg : IsUnit (v g + 1)) :
    harrisCayleyPoint n I d (harrisCayleyCoord n I d g) = g := by
  apply Subtype.ext
  apply Units.ext
  change v _ = v g
  rw [harrisUnitaryMatrix_harrisCayleyPoint (harrisCayleyCoord_mem hg), harrisCayleyParam_coord hg,
    cayleyTransform_cayleyInverse hg]

theorem harrisCayleyCoord_point {x : Fc} (hx : x ∈ harrisCayleyDomain n I d) :
    harrisCayleyCoord n I d (harrisCayleyPoint n I d x) = x := by
  rw [harrisCayleyCoord, harrisUnitaryMatrix_harrisCayleyPoint hx, cayleyInverse_cayleyTransform hx,
    harrisCayleyParam, subspaceProj_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- Near a parameter where the group points `γ t` have `γ t + 1` invertible, they are the
Cayley points of their Cayley coordinates. -/
theorem eventually_harrisCayleyPoint_coord {γ : ℝ → G} {t₀ : ℝ}
    (hγ : ContinuousAt (fun t => v (γ t)) t₀) (h0 : IsUnit (v (γ t₀) + 1)) :
    ∀ᶠ t in 𝓝 t₀, harrisCayleyCoord n I d (γ t) ∈ harrisCayleyDomain n I d ∧
      harrisCayleyPoint n I d (harrisCayleyCoord n I d (γ t)) = γ t := by
  have hc : ContinuousAt (fun t => v (γ t) + 1) t₀ := hγ.add continuousAt_const
  filter_upwards [hc.preimage_mem_nhds (Units.isOpen.mem_nhds h0)] with t ht
  exact ⟨harrisCayleyCoord_mem ht, harrisCayleyPoint_coord ht⟩

/-- The Cayley parameters depend analytically on the coordinates. -/
theorem analyticAt_harrisCayleyParam (x : Fc) : AnalyticAt ℝ (harrisCayleyParam n I d) x :=
  ((S).subtypeL.comp ((harrisLieCoord n I d).symm : Fc →L[ℝ] S)).analyticAt x

/-- The matrices of the Cayley points are analytic on the chart domain. -/
theorem analyticOnNhd_harrisUnitaryMatrix_harrisCayleyPoint :
    AnalyticOnNhd ℝ (fun x => cayleyTransform (harrisCayleyParam n I d x))
      (harrisCayleyDomain n I d) := fun x hx =>
  (analyticAt_cayleyTransform hx).comp (analyticAt_harrisCayleyParam x)

/-- A function on the group that is smooth in the exponential charts is smooth in the Cayley
chart. -/
theorem contDiffOn_comp_harrisCayleyPoint {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : G → F'} (hf : ∀ g : G, ContDiffAt ℝ ∞ (fun Y : S => f (E Y * g)) 0) :
    ContDiffOn ℝ ∞ (fun x => f (harrisCayleyPoint n I d x)) (harrisCayleyDomain n I d) := by
  refine contDiffOn_comp_of_contDiffAt_exp hf isOpen_harrisCayleyDomain ?_
  exact (analyticOnNhd_harrisUnitaryMatrix_harrisCayleyPoint.contDiffOn_of_completeSpace).congr
    fun x hx => harrisUnitaryMatrix_harrisCayleyPoint hx

variable (n I d) in
/-- The left-invariant vector field of `X` in the Cayley chart, `Y ↦ ½ (1 + Y) X (1 - Y)` in
Euclidean coordinates, as a linear map in `X`. -/
def harrisCayleyFrameMap (x : Fc) : S →L[ℝ] Fc :=
  (harrisLieCoord n I d : S →L[ℝ] Fc).comp ((subspaceProj S).comp
    (((1 / 2 : ℝ) • ContinuousLinearMap.mulLeftRight ℝ M (1 + harrisCayleyParam n I d x)
      (1 - harrisCayleyParam n I d x)).comp (S).subtypeL))

variable (n I d) in
/-- The left-invariant vector field of `X` in the Cayley chart. -/
def harrisCayleyFrame (X : S) (x : Fc) : Fc := harrisCayleyFrameMap n I d x X

theorem harrisCayleyFrame_apply (X : S) (x : Fc) :
    harrisCayleyFrame n I d X x = harrisLieCoord n I d (subspaceProj S ((1 / 2 : ℝ) •
      ((1 + harrisCayleyParam n I d x) * (X : M) * (1 - harrisCayleyParam n I d x)))) := by
  rfl

/-- The Cayley frame fields are analytic. -/
theorem analyticOnNhd_harrisCayleyFrame (X : S) :
    AnalyticOnNhd ℝ (harrisCayleyFrame n I d X) univ := by
  intro x _
  have hY := analyticAt_harrisCayleyParam (n := n) (I := I) (d := d) x
  have hc (c : M) : AnalyticAt ℝ (fun _ : Fc => c) x := analyticAt_const
  have h1 : AnalyticAt ℝ (fun y => (1 : M) + harrisCayleyParam n I d y) x := (hc 1).add hY
  have h2 : AnalyticAt ℝ (fun y => (1 + harrisCayleyParam n I d y) * (X : M)) x :=
    h1.mul (hc (X : M))
  have h3 : AnalyticAt ℝ (fun y => (1 : M) - harrisCayleyParam n I d y) x := (hc 1).sub hY
  have h4 : AnalyticAt ℝ (fun y => (1 + harrisCayleyParam n I d y) * (X : M) *
      (1 - harrisCayleyParam n I d y)) x := h2.mul h3
  have h : AnalyticAt ℝ (fun y => (1 / 2 : ℝ) • ((1 + harrisCayleyParam n I d y) * (X : M) *
      (1 - harrisCayleyParam n I d y))) x :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : Fc => (1 / 2 : ℝ)) x).smul h4
  have hL := ((harrisLieCoord n I d : S →L[ℝ] Fc).comp (subspaceProj S)).analyticAt
    ((1 / 2 : ℝ) • ((1 + harrisCayleyParam n I d x) * (X : M) * (1 - harrisCayleyParam n I d x)))
  have := AnalyticAt.comp (g := ⇑((harrisLieCoord n I d : S →L[ℝ] Fc).comp (subspaceProj S)))
    (f := fun y => (1 / 2 : ℝ) • ((1 + harrisCayleyParam n I d y) * (X : M) *
      (1 - harrisCayleyParam n I d y))) hL h
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  rw [harrisCayleyFrame_apply]
  rfl

/-- On the chart domain the Cayley frame of a spanning family of the Lie model spans: no
nonzero covector vanishes on all of its fields. -/
theorem harrisCayleyFrame_span {ι : Type*} {b : ι → S} (hb : Submodule.span ℝ (range b) = ⊤)
    {x : Fc} (hx : x ∈ harrisCayleyDomain n I d) (ξ : Fc →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    ∃ i, ξ (harrisCayleyFrame n I d (b i) x) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hξ
  set Y := harrisCayleyParam n I d x
  have hY := harrisCayleyParam_skew (n := n) (I := I) (d := d) x
  have h : IsUnit (1 - Y) := hx
  have hσA : σ (1 - Y) = 1 + Y := by
    rw [AlgebraInvolution.apply_sub, (σ).apply_one, hY, sub_neg_eq_add]
  have hσB : σ (1 + Y) = 1 - Y := by
    rw [(σ).apply_add, (σ).apply_one, hY, ← sub_eq_add_neg]
  obtain ⟨hB, hBinv⟩ := (σ).isUnit_and_inverse h
  rw [hσA] at hB hBinv
  obtain ⟨-, hAinv⟩ := (σ).isUnit_and_inverse hB
  rw [hσB] at hAinv
  have hL : ξ.toLinearMap.comp (harrisCayleyFrameMap n I d x).toLinearMap = 0 :=
    LinearMap.ext_on_range hb fun i => by simpa [harrisCayleyFrame] using hall i
  ext w
  set Z : M := (((harrisLieCoord n I d).symm w : S) : M)
  have hZ : σ Z = -Z := mem_harrisUnitaryLieModel_iff.mp ((harrisLieCoord n I d).symm w).2
  set X : M := (2 : ℝ) • (Ring.inverse (1 + Y) * Z * Ring.inverse (1 - Y))
  have hX : X ∈ S := by
    refine mem_harrisUnitaryLieModel_iff.mpr ?_
    simp only [X, (σ).apply_smul, (σ).apply_mul, hZ, ← hAinv, ← hBinv, mul_neg, neg_mul,
      smul_neg, mul_assoc]
  have hframe : harrisCayleyFrame n I d ⟨X, hX⟩ x = w := by
    rw [harrisCayleyFrame_apply]
    have hB1 : (1 + Y) * Ring.inverse (1 + Y) = 1 := Ring.mul_inverse_cancel _ hB
    have hA1 : Ring.inverse (1 - Y) * (1 - Y) = 1 := Ring.inverse_mul_cancel _ h
    have e : (1 / 2 : ℝ) • ((1 + Y) * X * (1 - Y)) = Z := by
      simp only [X, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [show (1 + Y) * (Ring.inverse (1 + Y) * Z * Ring.inverse (1 - Y)) * (1 - Y) =
          ((1 + Y) * Ring.inverse (1 + Y)) * Z * (Ring.inverse (1 - Y) * (1 - Y)) by
        simp only [mul_assoc], hB1, hA1, one_mul, mul_one]
      norm_num
    change harrisLieCoord n I d (subspaceProj S ((1 / 2 : ℝ) • ((1 + Y) * X * (1 - Y)))) = w
    rw [e, subspaceProj_coe, ContinuousLinearEquiv.apply_symm_apply]
  have h0 : ξ (harrisCayleyFrameMap n I d x ⟨X, hX⟩) = 0 := by
    simpa using LinearMap.congr_fun hL ⟨X, hX⟩
  rw [← hframe]
  simpa [harrisCayleyFrame] using h0

/-- **The Cayley frame differentiates along left translations.** If `f` is differentiable in
the Cayley chart at `x` and `t ↦ f (g exp(t X))` has derivative `L` at `0`, where `g` is the
Cayley point of `x`, then the derivative of `f` in the chart along the Cayley frame field of
`X` is `L`. -/
theorem fderiv_comp_harrisCayleyPoint_frame {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {f : G → F'} {x : Fc} (hx : x ∈ harrisCayleyDomain n I d) (X : S) {L : F'}
    (hdiff : DifferentiableAt ℝ (fun y => f (harrisCayleyPoint n I d y)) x)
    (hL : HasDerivAt (fun t : ℝ => f (harrisCayleyPoint n I d x * E (t • X))) L 0) :
    fderiv ℝ (fun y => f (harrisCayleyPoint n I d y)) x (harrisCayleyFrame n I d X x) = L := by
  set Y := harrisCayleyParam n I d x
  set g := harrisCayleyPoint n I d x
  have hgv : v g = cayleyTransform Y := harrisUnitaryMatrix_harrisCayleyPoint hx
  have hβv (t : ℝ) : v (g * E (t • X)) = cayleyTransform Y * exp (t • (X : M)) := by
    rw [← hgv]
    rfl
  let β : ℝ → Fc := fun t => harrisCayleyCoord n I d (g * E (t • X))
  have hβ : HasDerivAt β (harrisCayleyFrame n I d X x) 0 := by
    have h := hasDerivAt_cayleyInverse_mul_exp hx (X : M)
    have h' := ((harrisLieCoord n I d : S →L[ℝ] Fc).comp
      (subspaceProj S)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    rw [harrisCayleyFrame_apply]
    convert h' using 1
    · funext t
      simp only [β, harrisCayleyCoord, hβv, Function.comp_apply]
      rfl
    · rfl
  have hβ0 : x = β 0 := by
    simp only [β, zero_smul, harrisUnitaryExp_zero, mul_one]
    exact (harrisCayleyCoord_point hx).symm
  have hcont : ContinuousAt (fun t : ℝ => v (g * E (t • X))) 0 := by
    simp only [hβv]
    exact (continuous_const.mul ((NormedSpace.exp_continuous).comp
      (continuous_id.smul continuous_const))).continuousAt
  have h0 : IsUnit (v (g * E ((0 : ℝ) • X)) + 1) := by
    rw [zero_smul, harrisUnitaryExp_zero, mul_one]
    exact isUnit_harrisUnitaryMatrix_harrisCayleyPoint_add_one hx
  have hev : (fun t : ℝ => f (g * E (t • X))) =ᶠ[𝓝 0]
      fun t => f (harrisCayleyPoint n I d (β t)) := by
    filter_upwards [eventually_harrisCayleyPoint_coord hcont h0] with t ht
    rw [ht.2]
  have h1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hβ hβ0
  exact (h1.congr_of_eventuallyEq hev).unique hL

/-- The Cayley coordinates of a one-parameter subgroup are analytic near `0`, and there the
Cayley points of these coordinates recover the subgroup. -/
theorem analyticAt_harrisCayleyCoord_exp (Y₀ : S) :
    AnalyticAt ℝ (fun t : ℝ => harrisCayleyCoord n I d (E (t • Y₀))) 0 ∧
      harrisCayleyCoord n I d (E ((0 : ℝ) • Y₀)) = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), harrisCayleyCoord n I d (E (t • Y₀)) ∈ harrisCayleyDomain n I d ∧
        harrisCayleyPoint n I d (harrisCayleyCoord n I d (E (t • Y₀))) = E (t • Y₀) := by
  have hv (t : ℝ) : v (E (t • Y₀)) = exp (t • (Y₀ : M)) := rfl
  have h0 : IsUnit (v (E ((0 : ℝ) • Y₀)) + 1) := by
    rw [hv, zero_smul, exp_zero]
    exact isUnit_one_add_one
  refine ⟨?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℝ (fun t : ℝ => exp (t • (Y₀ : M))) 0 :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const)
    have h2 : AnalyticAt ℝ cayleyInverse (exp ((0 : ℝ) • (Y₀ : M))) :=
      analyticAt_cayleyInverse (by rw [← hv]; exact h0)
    have h3 : AnalyticAt ℝ (fun t : ℝ => cayleyInverse (exp (t • (Y₀ : M)))) 0 :=
      AnalyticAt.comp (g := cayleyInverse) (f := fun t : ℝ => exp (t • (Y₀ : M))) h2 h1
    exact (((harrisLieCoord n I d : S →L[ℝ] Fc).comp (subspaceProj S)).analyticAt _).comp h3
  · rw [zero_smul, harrisUnitaryExp_zero, ← harrisCayleyPoint_zero (n := n) (I := I) (d := d),
      harrisCayleyCoord_point zero_mem_harrisCayleyDomain]
  · refine eventually_harrisCayleyPoint_coord ?_ h0
    simp only [hv]
    exact ((NormedSpace.exp_continuous).comp (continuous_id.smul continuous_const)).continuousAt

end Harris

end Langlands.Shimura
