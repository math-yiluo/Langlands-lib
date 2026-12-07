import Langlands.Representation.Archimedean.SubmoduleCompactPolynomialAnnihilation
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Shimura.Unitary.HarrisUnitaryFrobeniusFrame

/-!
# The sum-of-squares operator of the Harris norm-one group on a derivative-stable subspace

For a representation `π` of the Harris norm-one group, the orbit derivative
`dπ(Y) w = d/dt π(exp(t Y)) w |_{t=0}` is computed as the Fréchet derivative of
`Z ↦ π(exp Z) w` at `0` in direction `Y`, which is real linear in `Y`. It satisfies
`dπ(Y) (π(g) w) = π(g) dπ(g⁻¹ Y g) w`. On a subspace `W` of vectors with differentiable orbit
maps that is stable under all `dπ(Y)`, the sum of squares `Δ = ∑_k dπ(X_k)²` over the spanning
family `harrisLieFrame` commutes with the compact subgroup, and therefore annihilates each
compact-finite vector of `W` by a monic polynomial when `π` is admissible. See
`HarrisUnitaryCompactLaplacian.md`.
-/

noncomputable section

open NormedSpace
open scoped ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryExp n I d
local notation "σ" => harrisArchimedeanInvolution n I d

section Conjugation

omit [Fintype I] in
/-- The involution sends the matrix of a point of the norm-one group to its inverse. -/
theorem harrisArchimedeanInvolution_matrix (g : G) :
    σ (harrisUnitaryMatrix g) = ((g.val⁻¹ : (M)ˣ) : M) := by
  have h : harrisUnitaryMatrix g * σ (harrisUnitaryMatrix g) = 1 :=
    ((σ).mem_unitary_iff g.val).mp g.property
  calc σ (harrisUnitaryMatrix g)
      = ((g.val⁻¹ : (M)ˣ) : M) * (harrisUnitaryMatrix g * σ (harrisUnitaryMatrix g)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((g.val⁻¹ : (M)ˣ) : M) := by rw [h, mul_one]

omit [Fintype I] in
/-- The matrix of a point of the compact subgroup is unitary. -/
theorem star_harrisUnitaryMatrix_of_mem {κ : G} (hκ : κ ∈ harrisUnitaryCompact n I d) :
    star (harrisUnitaryMatrix κ) = ((κ.val⁻¹ : (M)ˣ) : M) := by
  have h : harrisUnitaryMatrix κ * star (harrisUnitaryMatrix κ) = 1 :=
    funext fun i => (mem_harrisUnitaryCompact_iff κ).mp hκ i
  calc star (harrisUnitaryMatrix κ)
      = ((κ.val⁻¹ : (M)ˣ) : M) * (harrisUnitaryMatrix κ * star (harrisUnitaryMatrix κ)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((κ.val⁻¹ : (M)ˣ) : M) := by rw [h, mul_one]

variable (n I d) in
/-- The adjoint action `Y ↦ g⁻¹ Y g` of a point of the norm-one group on the real Lie model. -/
def harrisLieAdInv (g : G) : S →ₗ[ℝ] S :=
  harrisLieConj n I d (harrisArchimedeanInvolution_matrix g)

theorem harrisLieAdInv_apply (g : G) (Y : S) :
    (harrisLieAdInv n I d g Y : M) = ((g.val⁻¹ : (M)ˣ) : M) * (Y : M) * harrisUnitaryMatrix g :=
  rfl

/-- The exponential intertwines the adjoint action with conjugation in the group. -/
theorem harrisUnitaryExp_adInv (g : G) (Y : S) :
    E (harrisLieAdInv n I d g Y) = g⁻¹ * E Y * g := by
  apply Subtype.ext
  apply Units.ext
  change exp (((g.val⁻¹ : (M)ˣ) : M) * (Y : M) * (g.val : M)) =
    ((g.val⁻¹ : (M)ˣ) : M) * exp (Y : M) * (g.val : M)
  exact exp_units_conj' g.val (Y : M)

end Conjugation

section OrbitDerivative

/-- The orbit derivative `dπ(Y) w`: the derivative at `0` of `Z ↦ π(exp Z) w` in the
direction `Y`. -/
def harrisOrbitDerivative (π : G →* (V →L[ℂ] V)) (Y : S) (w : V) : V :=
  fderiv ℝ (fun Z : S => π (E Z) w) 0 Y

variable {π : HarrisUnitaryGroup n I d →* (V →L[ℂ] V)}

/-- For a vector with differentiable orbit map at the identity, the orbit derivative is the
derivative along the one-parameter subgroup. -/
theorem hasDerivAt_harrisOrbitDerivative {w : V}
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) (Y : S) :
    HasDerivAt (fun t : ℝ => π (E (t • Y)) w) (harrisOrbitDerivative π Y w) 0 := by
  have h := hw.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' 0).smul_const Y)
    (zero_smul ℝ Y).symm
  simp only [Function.comp_def, one_smul] at h
  exact h

theorem harrisOrbitDerivative_eq_of_hasDerivAt {w w' : V}
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) {Y : S}
    (h : HasDerivAt (fun t : ℝ => π (E (t • Y)) w) w' 0) :
    harrisOrbitDerivative π Y w = w' :=
  (hasDerivAt_harrisOrbitDerivative hw Y).unique h

theorem harrisOrbitDerivative_add_left (Y Y' : S) (w : V) :
    harrisOrbitDerivative π (Y + Y') w =
      harrisOrbitDerivative π Y w + harrisOrbitDerivative π Y' w :=
  map_add _ Y Y'

theorem harrisOrbitDerivative_smul_left (r : ℝ) (Y : S) (w : V) :
    harrisOrbitDerivative π (r • Y) w = r • harrisOrbitDerivative π Y w :=
  map_smul _ r Y

theorem harrisOrbitDerivative_add {v w : V}
    (hv : DifferentiableAt ℝ (fun Z : S => π (E Z) v) 0)
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) (Y : S) :
    harrisOrbitDerivative π Y (v + w) =
      harrisOrbitDerivative π Y v + harrisOrbitDerivative π Y w := by
  have he : (fun Z : S => π (E Z) (v + w)) = fun Z => π (E Z) v + π (E Z) w :=
    funext fun Z => map_add _ v w
  unfold harrisOrbitDerivative
  have h : HasFDerivAt (fun Z : S => π (E Z) v + π (E Z) w)
      (fderiv ℝ (fun Z : S => π (E Z) v) 0 + fderiv ℝ (fun Z : S => π (E Z) w) 0) 0 :=
    hv.hasFDerivAt.add hw.hasFDerivAt
  rw [he, h.fderiv]
  rfl

theorem harrisOrbitDerivative_smul (c : ℂ) {w : V}
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) (Y : S) :
    harrisOrbitDerivative π Y (c • w) = c • harrisOrbitDerivative π Y w := by
  have he : (fun Z : S => π (E Z) (c • w)) = fun Z => c • π (E Z) w :=
    funext fun Z => map_smul _ c w
  unfold harrisOrbitDerivative
  have h : HasFDerivAt (fun Z : S => c • π (E Z) w)
      (c • fderiv ℝ (fun Z : S => π (E Z) w) 0) 0 :=
    hw.hasFDerivAt.const_smul c
  rw [he, h.fderiv]
  rfl

theorem harrisOrbitDerivative_real_smul (r : ℝ) {w : V}
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) (Y : S) :
    harrisOrbitDerivative π Y (r • w) = r • harrisOrbitDerivative π Y w := by
  rw [← Complex.coe_smul, harrisOrbitDerivative_smul (r : ℂ) hw, Complex.coe_smul]

private theorem orbit_apply_eq (g : G) (w : V) :
    (fun Z : S => π (E Z) (π g w)) =
      (π g).restrictScalars ℝ ∘ (fun Z : S => π (E Z) w) ∘ harrisLieAdInv n I d g := by
  funext Z
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    harrisUnitaryExp_adInv]
  have h1 : π (E Z) (π g w) = π (E Z * g) w := by rw [map_mul]; rfl
  have h2 : π g (π (g⁻¹ * E Z * g) w) = π (g * (g⁻¹ * E Z * g)) w := by
    rw [map_mul π g (g⁻¹ * E Z * g)]; rfl
  rw [h1, h2, mul_assoc g⁻¹, mul_inv_cancel_left]

private theorem hasFDerivAt_orbit_apply (g : G) {w : V}
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) :
    HasFDerivAt (fun Z : S => π (E Z) (π g w))
      (((π g).restrictScalars ℝ).comp ((fderiv ℝ (fun Z : S => π (E Z) w) 0).comp
        (LinearMap.toContinuousLinearMap (harrisLieAdInv n I d g)))) 0 := by
  rw [orbit_apply_eq]
  let A : S →L[ℝ] S := LinearMap.toContinuousLinearMap (harrisLieAdInv n I d g)
  have hA0 : A 0 = 0 := map_zero A
  have h1 : HasFDerivAt (fun Z : S => π (E Z) w) (fderiv ℝ (fun Z : S => π (E Z) w) 0) (A 0) := by
    rw [hA0]
    exact hw.hasFDerivAt
  exact ((π g).restrictScalars ℝ).hasFDerivAt.comp 0 (h1.comp 0 A.hasFDerivAt)

/-- Translates of vectors with differentiable orbit maps have differentiable orbit maps. -/
theorem differentiableAt_orbit_apply (g : G) {w : V}
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) :
    DifferentiableAt ℝ (fun Z : S => π (E Z) (π g w)) 0 :=
  (hasFDerivAt_orbit_apply g hw).differentiableAt

/-- **Equivariance of the orbit derivative.** `dπ(Y) (π(g) w) = π(g) dπ(g⁻¹ Y g) w`. -/
theorem harrisOrbitDerivative_apply (g : G) {w : V}
    (hw : DifferentiableAt ℝ (fun Z : S => π (E Z) w) 0) (Y : S) :
    harrisOrbitDerivative π Y (π g w) =
      π g (harrisOrbitDerivative π (harrisLieAdInv n I d g Y) w) := by
  unfold harrisOrbitDerivative
  rw [(hasFDerivAt_orbit_apply g hw).fderiv]
  rfl

end OrbitDerivative

section Laplacian

variable {π : HarrisUnitaryGroup n I d →* (V →L[ℂ] V)} {W : Submodule ℂ V}
  (hdiff : ∀ w ∈ W,
    DifferentiableAt ℝ (fun Z : HarrisUnitaryLieModel n I d => π (harrisUnitaryExp n I d Z) w) 0)
  (hmem : ∀ (Y : HarrisUnitaryLieModel n I d), ∀ w ∈ W, harrisOrbitDerivative π Y w ∈ W)

variable (π W) in
/-- The orbit derivative `dπ(Y)` as an operator on a derivative-stable subspace `W` of vectors
with differentiable orbit maps. -/
def harrisOrbitDerivativeEnd (Y : S) : Module.End ℂ W where
  toFun w := ⟨harrisOrbitDerivative π Y w, hmem Y w w.2⟩
  map_add' v w := Subtype.ext (harrisOrbitDerivative_add (hdiff v v.2) (hdiff w w.2) Y)
  map_smul' c w := Subtype.ext (harrisOrbitDerivative_smul c (hdiff w w.2) Y)

theorem coe_harrisOrbitDerivativeEnd_apply (Y : S) (w : W) :
    (harrisOrbitDerivativeEnd π W hdiff hmem Y w : V) = harrisOrbitDerivative π Y w :=
  rfl

variable (π W) in
/-- The sum of squares `Δ = ∑_k dπ(X_k)²` over the frame `harrisLieFrame` of the real Lie
model, as an operator on `W`. -/
def harrisCompactLaplacian : Module.End ℂ W :=
  ∑ k, harrisOrbitDerivativeEnd π W hdiff hmem (harrisLieFrame n I d k) *
    harrisOrbitDerivativeEnd π W hdiff hmem (harrisLieFrame n I d k)

theorem coe_harrisCompactLaplacian_apply (w : W) :
    (harrisCompactLaplacian π W hdiff hmem w : V) =
      ∑ k, harrisOrbitDerivative π (harrisLieFrame n I d k)
        (harrisOrbitDerivative π (harrisLieFrame n I d k) w) := by
  simp only [harrisCompactLaplacian, LinearMap.sum_apply, Submodule.coe_sum]
  rfl

/-- The iterated orbit derivative `(Y, Z) ↦ dπ(Y) dπ(Z) w` of a vector of `W`, as a real
bilinear map. -/
private def iteratedOrbitDerivative (w : W) : S →ₗ[ℝ] S →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun Y Z => harrisOrbitDerivative π Y (harrisOrbitDerivative π Z w))
    (fun Y Y' Z => harrisOrbitDerivative_add_left Y Y' _)
    (fun r Y Z => harrisOrbitDerivative_smul_left r Y _)
    (fun Y Z Z' => by
      rw [harrisOrbitDerivative_add_left,
        harrisOrbitDerivative_add (hdiff _ (hmem Z w w.2)) (hdiff _ (hmem Z' w w.2))])
    (fun r Y Z => by
      rw [harrisOrbitDerivative_smul_left,
        harrisOrbitDerivative_real_smul r (hdiff _ (hmem Z w w.2))])

include hdiff hmem in
/-- **The sum of squares commutes with the compact subgroup.** -/
theorem harrisCompactLaplacian_apply_compact
    (hWK : ∀ (k : harrisUnitaryCompact n I d), ∀ w ∈ W, π (k : G) w ∈ W)
    (k : harrisUnitaryCompact n I d) (w : W) :
    (harrisCompactLaplacian π W hdiff hmem ⟨π (k : G) w, hWK k w w.2⟩ : V) =
      π (k : G) (harrisCompactLaplacian π W hdiff hmem w : V) := by
  rw [coe_harrisCompactLaplacian_apply, coe_harrisCompactLaplacian_apply]
  have hstep (Y : S) (u : V) (hu : u ∈ W) :
      harrisOrbitDerivative π Y (π (k : G) u) =
        π (k : G) (harrisOrbitDerivative π (harrisLieAdInv n I d (k : G) Y) u) :=
    harrisOrbitDerivative_apply (k : G) (hdiff u hu) Y
  have hterm (Y : S) :
      harrisOrbitDerivative π Y (harrisOrbitDerivative π Y (π (k : G) w)) =
        π (k : G) (iteratedOrbitDerivative hdiff hmem w (harrisLieAdInv n I d (k : G) Y)
          (harrisLieAdInv n I d (k : G) Y)) := by
    rw [hstep Y w w.2, hstep Y _ (hmem _ w w.2)]
    rfl
  simp only [hterm]
  rw [← map_sum]
  congr 1
  have h := sum_harrisLieFrame_conj (n := n) (I := I) (d := d)
    (Units.mul_inv (k : G).val) (Units.inv_mul (k : G).val)
    (star_harrisUnitaryMatrix_of_mem k.2) (harrisArchimedeanInvolution_matrix (k : G))
    (iteratedOrbitDerivative hdiff hmem w)
  exact h

include hdiff hmem in
/-- **Monic annihilation by the sum of squares.** If `π` is continuous and admissible for the
compact subgroup and `W` is stable under the compact subgroup, every compact-finite vector of
`W` is annihilated by a monic polynomial in `Δ`. -/
theorem exists_monic_aeval_harrisCompactLaplacian_eq_zero
    (hπ : IsContinuousRepresentation π)
    (hadm : Archimedean.IsAdmissible π (harrisUnitaryCompact n I d))
    (hWK : ∀ (k : harrisUnitaryCompact n I d), ∀ w ∈ W, π (k : G) w ∈ W) {w : W}
    (hw : FiniteVectors.IsFiniteVector
      (normCompactRepresentation (harrisUnitaryCompact n I d) π) (w : V)) :
    ∃ p : Polynomial ℂ, p.Monic ∧
      Polynomial.aeval (harrisCompactLaplacian π W hdiff hmem) p w = 0 :=
  exists_monic_aeval_eq_zero_of_isFiniteVector_submodule π _ hπ hadm W hWK
    (harrisCompactLaplacian π W hdiff hmem) (harrisCompactLaplacian_apply_compact hdiff hmem hWK) hw

end Laplacian

end Langlands.Shimura
