import Langlands.Shimura.Unitary.HarrisUnitaryBall

/-!
# The orbit map of the negative-line ball and its frames

The orbit map `harrisOrbitMap d a = harrisBallCoordinates (a d, 0)` sends an ambient matrix tuple
to the fractional image of the origin under its distinguished component. On the norm-one group
it is `g ↦ g • 0`, and it is smooth on the open set `harrisOrbitDomain r I d`.

The frame `harrisBallFrame g Y` is the derivative of the orbit map at `g` in the direction of
the left translate `g Y`, so it is the velocity of `t ↦ g γ(t) • 0` for a tangent curve `γ`
with tangent `Y` (`IsHarrisUnitaryTangent.hasDerivAt_harrisOrbitMap`). The frames satisfy
* `harrisBallFrame_mul`: the frame at `h g` is the derivative of the action of `h` applied to
  the frame at `g`;
* `harrisBallFrame_mul_compact`: for `k` in the compact subgroup, the frame at `g k` is the frame
  at `g` composed with conjugation by `k`;
* `harrisBallFrame_eq_zero`: the frame kills the model tangents whose distinguished component
  commutes with the signature matrix;
* `harrisBallFrame_one_apply`: at the identity the frame is the last column of the
  distinguished component, above the diagonal.

`harrisBallLift` is a real-linear right inverse of the frame at the identity with values in the
Lie model, whose defect `Y - lift(frame Y)` commutes with the signature matrix
(`harrisBallLift_sub_commute`).
-/

noncomputable section

open Matrix Set NormedSpace
open scoped ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "J" => signatureMatrix (r + 1) r
local notation "v" => harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
local notation "o" => harrisBallOrigin r

/-! ## The orbit map -/

variable (d) in
/-- The orbit map of the origin on ambient matrix tuples: the fractional image of the origin
under the distinguished component. -/
def harrisOrbitMap (a : I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Fin r → ℂ :=
  harrisBallCoordinates (a d, 0)

variable (r I d) in
/-- The ambient tuples whose distinguished component has a nonzero last diagonal entry: the
domain of the fractional formula for the orbit map. -/
def harrisOrbitDomain : Set (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :=
  (fun a => (a d, (0 : Fin r → ℂ))) ⁻¹' harrisBallCoordinateDomain r

omit [Fintype I] [DecidableEq I] in
theorem isOpen_harrisOrbitDomain : IsOpen (harrisOrbitDomain r I d) :=
  isOpen_harrisBallCoordinateDomain.preimage ((continuous_apply d).prodMk continuous_const)

omit [Fintype I] in
theorem harrisUnitaryMatrix_mem_harrisOrbitDomain (g : G) : v g ∈ harrisOrbitDomain r I d :=
  harrisBallAction_mem_coordinateDomain g o

omit [DecidableEq I] in
theorem contDiffOn_harrisOrbitMap :
    ContDiffOn ℝ ∞ (harrisOrbitMap d : M → V) (harrisOrbitDomain r I d) :=
  contDiffOn_harrisBallCoordinates.comp
    ((contDiff_apply ℝ (fun _ : I => A) d).prodMk contDiff_const).contDiffOn fun _ ha => ha

omit [DecidableEq I] in
theorem differentiableAt_harrisOrbitMap {a : M} (ha : a ∈ harrisOrbitDomain r I d) :
    DifferentiableAt ℝ (harrisOrbitMap d) a :=
  (contDiffOn_harrisOrbitMap.contDiffAt (isOpen_harrisOrbitDomain.mem_nhds ha)).differentiableAt
    (by simp)

omit [Fintype I] in
/-- On the norm-one group the orbit map is the action on the origin. -/
theorem harrisOrbitMap_harrisUnitaryMatrix (g : G) : harrisOrbitMap d (v g) = (g • o).val := rfl

omit [Fintype I] [DecidableEq I] in
/-- Left multiplication on the orbit map is the fractional action on affine coordinates. -/
theorem harrisOrbitMap_mul (b : M) {a : M} (ha : a ∈ harrisOrbitDomain r I d) :
    harrisOrbitMap d (b * a) = harrisBallCoordinates (b d, harrisOrbitMap d a) :=
  harrisBallCoordinates_mul ha

omit [Fintype I] in
/-- The orbit map is invariant under right multiplication by the compact subgroup. -/
theorem harrisOrbitMap_mul_compact (a : M) {k : G} (hk : k ∈ K) :
    harrisOrbitMap d (a * v k) = harrisOrbitMap d a := by
  rw [harrisOrbitMap_mul a (harrisUnitaryMatrix_mem_harrisOrbitDomain k),
    harrisOrbitMap_harrisUnitaryMatrix]
  rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff] at hk
  rw [hk]
  rfl

/-! ## The action on affine coordinates -/

/-- The fractional action of a point of the norm-one group on affine coordinates. -/
def harrisBallMap (g : G) (z : V) : V := harrisBallCoordinates (v g d, z)

omit [Fintype I] in
theorem contDiffOn_harrisBallMap (g : G) :
    ContDiffOn ℝ ∞ (harrisBallMap g) (harrisNegativeBallSet r) :=
  contDiffOn_harrisBallCoordinates.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun z hz => harrisBallAction_mem_coordinateDomain g ⟨z, hz⟩

omit [Fintype I] in
theorem harrisBallMap_val (g : G) (z : HarrisNegativeBall r) :
    harrisBallMap g z.val = (g • z).val := rfl

omit [Fintype I] in
theorem differentiableAt_harrisBallMap (g : G) {z : V} (hz : z ∈ harrisNegativeBallSet r) :
    DifferentiableAt ℝ (harrisBallMap g) z :=
  ((contDiffOn_harrisBallMap g).contDiffAt
    ((isOpen_harrisNegativeBallSet r).mem_nhds hz)).differentiableAt (by simp)

/-! ## Frames -/

/-- The frame at `g`: the derivative of the orbit map at `g` in the direction of the left
translate `g Y`. -/
def harrisBallFrame (g : G) : M →L[ℝ] V :=
  (fderiv ℝ (harrisOrbitMap d) (v g)).comp (ContinuousLinearMap.mul ℝ M (v g))

theorem harrisBallFrame_apply (g : G) (Y : M) :
    harrisBallFrame g Y = fderiv ℝ (harrisOrbitMap d) (v g) (v g * Y) := rfl

/-- The velocity of the orbit map along a curve through `g` with velocity `g Y` is the frame. -/
theorem hasDerivAt_harrisOrbitMap_comp {g : G} {c : ℝ → M} {Y : M}
    (hc : HasDerivAt c (v g * Y) 0) (h0 : c 0 = v g) :
    HasDerivAt (fun t => harrisOrbitMap d (c t)) (harrisBallFrame g Y) 0 :=
  (differentiableAt_harrisOrbitMap (harrisUnitaryMatrix_mem_harrisOrbitDomain g)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hc h0.symm

/-- Along a tangent curve, the orbit of the origin moves with the frame. -/
theorem IsHarrisUnitaryTangent.hasDerivAt_harrisOrbitMap {γ : ℝ → G}
    {X : HarrisUnitaryLieAlgebra (r + 1) I} (hγ : IsHarrisUnitaryTangent γ X) (g : G) :
    HasDerivAt (fun t => harrisOrbitMap d (v (g * γ t))) (harrisBallFrame g X.matrices) 0 := by
  have hc : HasDerivAt (fun t => v (g * γ t)) (v g * X.matrices) 0 :=
    hγ.hasDerivAt_matrix.const_mul (v g)
  exact hasDerivAt_harrisOrbitMap_comp hc (by rw [hγ.1, mul_one])

/-- The frame at `h g` is the derivative of the action of `h` applied to the frame at `g`. -/
theorem harrisBallFrame_mul (h g : G) (Y : M) :
    harrisBallFrame (h * g) Y = fderiv ℝ (harrisBallMap h) (g • o).val (harrisBallFrame g Y) := by
  have hg := harrisUnitaryMatrix_mem_harrisOrbitDomain g
  have hhg : v h * v g ∈ harrisOrbitDomain r I d := harrisUnitaryMatrix_mem_harrisOrbitDomain (h * g)
  have hA : HasFDerivAt (harrisOrbitMap d ∘ ⇑(ContinuousLinearMap.mul ℝ M (v h)))
      ((fderiv ℝ (harrisOrbitMap d) (v h * v g)).comp (ContinuousLinearMap.mul ℝ M (v h))) (v g) :=
    (differentiableAt_harrisOrbitMap hhg).hasFDerivAt.comp (v g)
      (ContinuousLinearMap.mul ℝ M (v h)).hasFDerivAt
  have hB := (differentiableAt_harrisBallMap h (g • o).property).hasFDerivAt.comp (v g)
    (differentiableAt_harrisOrbitMap hg).hasFDerivAt
  have he : harrisOrbitMap d ∘ ⇑(ContinuousLinearMap.mul ℝ M (v h)) =ᶠ[𝓝 (v g)]
      harrisBallMap h ∘ harrisOrbitMap d := by
    filter_upwards [isOpen_harrisOrbitDomain.mem_nhds hg] with a ha
    exact harrisOrbitMap_mul (v h) ha
  have hu := hA.unique (hB.congr_of_eventuallyEq he)
  have h3 : fderiv ℝ (harrisOrbitMap d) (v h * v g) (v h * (v g * Y)) =
      fderiv ℝ (harrisBallMap h) (harrisOrbitMap d (v g))
        (fderiv ℝ (harrisOrbitMap d) (v g) (v g * Y)) :=
    congrArg (fun T : M →L[ℝ] V => T (v g * Y)) hu
  show fderiv ℝ (harrisOrbitMap d) (v h * v g) (v h * v g * Y) = _
  rw [mul_assoc]
  exact h3

/-- For `k` in the compact subgroup, the frame at `g k` is the frame at `g` composed with
conjugation by `k`. -/
theorem harrisBallFrame_mul_compact (g : G) {k : G} (hk : k ∈ K) (Y : M) :
    harrisBallFrame (g * k) Y = harrisBallFrame g (v k * Y * v k⁻¹) := by
  have hgk : v g * v k ∈ harrisOrbitDomain r I d :=
    harrisUnitaryMatrix_mem_harrisOrbitDomain (g * k)
  have hA : HasFDerivAt (harrisOrbitMap d ∘ ⇑((ContinuousLinearMap.mul ℝ M).flip (v k)))
      ((fderiv ℝ (harrisOrbitMap d) (v g * v k)).comp ((ContinuousLinearMap.mul ℝ M).flip (v k)))
      (v g) :=
    (differentiableAt_harrisOrbitMap hgk).hasFDerivAt.comp (v g)
      ((ContinuousLinearMap.mul ℝ M).flip (v k)).hasFDerivAt
  have he : harrisOrbitMap d ∘ ⇑((ContinuousLinearMap.mul ℝ M).flip (v k)) = harrisOrbitMap d :=
    funext fun a => harrisOrbitMap_mul_compact a hk
  rw [he] at hA
  have hkk : v k⁻¹ * v k = 1 := Units.inv_mul k.val
  have h3 : fderiv ℝ (harrisOrbitMap d) (v g) (v g * (v k * Y * v k⁻¹)) =
      fderiv ℝ (harrisOrbitMap d) (v g * v k) (v g * (v k * Y * v k⁻¹) * v k) :=
    congrArg (fun T : M →L[ℝ] V => T (v g * (v k * Y * v k⁻¹))) hA.fderiv
  have h4 : v g * (v k * Y * v k⁻¹) * v k = v g * v k * Y := by
    simp only [mul_assoc, hkk, mul_one]
  show fderiv ℝ (harrisOrbitMap d) (v g * v k) (v g * v k * Y) = _
  rw [harrisBallFrame_apply, h3, h4]

/-- The frame kills every model tangent whose distinguished component commutes with the
signature matrix. -/
theorem harrisBallFrame_eq_zero (g : G) {Y : M} (hY : Y ∈ (S : Submodule ℝ M))
    (hYJ : Y d * J = J * Y d) : harrisBallFrame g Y = 0 := by
  let Z : S := ⟨Y, hY⟩
  have hK (t : ℝ) : harrisUnitaryExp (r + 1) I d (t • Z) ∈ K := by
    rw [mem_harrisUnitaryCompact_iff_commute]
    change exp (t • Y) d * J = J * exp (t • Y) d
    have he : exp (t • Y) d = exp (t • Y d) :=
      map_exp (Pi.evalRingHom (fun _ : I => A) d) (continuous_apply d) (t • Y)
    rw [he]
    have hc : Commute (t • Y d) J := Commute.smul_left hYJ t
    exact hc.exp_left.eq
  have hd := (isHarrisUnitaryTangent_exp Z).hasDerivAt_harrisOrbitMap g
  have hconst : (fun t => harrisOrbitMap d (v (g * harrisUnitaryExp (r + 1) I d (t • Z)))) =
      fun _ => harrisOrbitMap d (v g) :=
    funext fun t => harrisOrbitMap_mul_compact (v g) (hK t)
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- At the identity, the frame is the part of the last column of the distinguished component
above the diagonal. -/
theorem harrisBallFrame_one_apply (Y : M) (j : Fin r) :
    harrisBallFrame (1 : G) Y j = Y d j.castSucc (Fin.last r) := by
  have hc : HasDerivAt (fun t : ℝ => (1 : M) + t • Y) (v (1 : G) * Y) 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add (1 : M)).congr_deriv
      (by rw [one_smul]; exact (one_mul Y).symm)
  have hd := hasDerivAt_harrisOrbitMap_comp hc (by simp; rfl)
  have hj := hasDerivAt_pi.mp hd j
  have hf : (fun t : ℝ => harrisOrbitMap d ((1 : M) + t • Y) j) =
      fun t : ℝ => ((t : ℂ) * Y d j.castSucc (Fin.last r)) /
        (1 + (t : ℂ) * Y d (Fin.last r) (Fin.last r)) := by
    funext t
    rw [harrisOrbitMap, harrisBallCoordinates_zero_apply]
    simp [Matrix.one_apply_ne (Fin.castSucc_ne_last j), Complex.real_smul]
  have hn : HasDerivAt (fun t : ℝ => (t : ℂ) * Y d j.castSucc (Fin.last r))
      (Y d j.castSucc (Fin.last r)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (Y d j.castSucc (Fin.last r))
  have hden : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * Y d (Fin.last r) (Fin.last r))
      (Y d (Fin.last r) (Fin.last r)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const
      (Y d (Fin.last r) (Fin.last r))).const_add 1
  have hq := hn.div hden (by simp)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one, sub_zero, one_pow,
    div_one] at hq
  rw [hf] at hj
  exact hj.unique hq

/-! ## A lift of the frame at the identity -/

/-- The Hermitian matrix `[[0, w], [w*, 0]]` with blocks of sizes `r` and `1`. -/
def harrisBallLiftMatrix (w : Fin r → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun a b => Fin.lastCases (Fin.lastCases 0 (fun j => star (w j)) b)
    (fun i => Fin.lastCases (w i) (fun _ => 0) b) a

@[simp] theorem harrisBallLiftMatrix_last_last (w : V) :
    harrisBallLiftMatrix w (Fin.last r) (Fin.last r) = 0 := by
  simp [harrisBallLiftMatrix]

@[simp] theorem harrisBallLiftMatrix_last_castSucc (w : V) (j : Fin r) :
    harrisBallLiftMatrix w (Fin.last r) j.castSucc = star (w j) := by
  simp [harrisBallLiftMatrix]

@[simp] theorem harrisBallLiftMatrix_castSucc_last (w : V) (i : Fin r) :
    harrisBallLiftMatrix w i.castSucc (Fin.last r) = w i := by
  simp [harrisBallLiftMatrix]

@[simp] theorem harrisBallLiftMatrix_castSucc_castSucc (w : V) (i j : Fin r) :
    harrisBallLiftMatrix w i.castSucc j.castSucc = 0 := by
  simp [harrisBallLiftMatrix]

private theorem harrisBallLift_mem (w : V) :
    (fun i : I => if i = d then harrisBallLiftMatrix w else 0) ∈ (S : Submodule ℝ M) := by
  rw [mem_harrisUnitaryLieModel_iff]
  funext i
  change signatureAdjoint (r + 1) (if i = d then r + 1 - 1 else r + 1)
    (if i = d then harrisBallLiftMatrix w else 0) = -(if i = d then harrisBallLiftMatrix w else 0)
  by_cases hi : i = d
  · rw [ite_eq_left hi, ite_eq_left hi, Nat.add_sub_cancel]
    change J * star (harrisBallLiftMatrix w) * J = -harrisBallLiftMatrix w
    ext a b
    simp only [signatureMatrix, mul_diagonal, diagonal_mul, Matrix.star_apply, Matrix.neg_apply]
    refine Fin.lastCases ?_ (fun i' => ?_) a <;> refine Fin.lastCases ?_ (fun j' => ?_) b <;>
      simp [Fin.is_lt]
  · rw [ite_eq_right hi, ite_eq_right hi]
    simp

variable (I d) in
/-- The real-linear lift of affine tangent vectors at the origin to the Lie model, supported at
the distinguished index. -/
def harrisBallLift : V →ₗ[ℝ] S where
  toFun w := ⟨fun i => if i = d then harrisBallLiftMatrix w else 0, harrisBallLift_mem w⟩
  map_add' w w' := by
    apply Subtype.ext
    funext i
    change (if i = d then harrisBallLiftMatrix (w + w') else 0) =
      (if i = d then harrisBallLiftMatrix w else 0) + (if i = d then harrisBallLiftMatrix w' else 0)
    by_cases hi : i = d
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
      ext a b
      refine Fin.lastCases ?_ (fun i' => ?_) a <;> refine Fin.lastCases ?_ (fun j' => ?_) b <;>
        simp
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, add_zero]
  map_smul' c w := by
    apply Subtype.ext
    funext i
    change (if i = d then harrisBallLiftMatrix (c • w) else 0) =
      c • (if i = d then harrisBallLiftMatrix w else 0)
    by_cases hi : i = d
    · rw [ite_eq_left hi, ite_eq_left hi]
      ext a b
      refine Fin.lastCases ?_ (fun i' => ?_) a <;> refine Fin.lastCases ?_ (fun j' => ?_) b <;>
        simp [Complex.real_smul]
    · rw [ite_eq_right hi, ite_eq_right hi, smul_zero]

theorem harrisBallLift_apply_self (w : V) :
    (harrisBallLift I d w : M) d = harrisBallLiftMatrix w := by
  change (if d = d then harrisBallLiftMatrix w else 0) = _
  rw [ite_eq_left rfl]

/-- The lift is a right inverse of the frame at the identity. -/
theorem harrisBallFrame_one_harrisBallLift (w : V) :
    harrisBallFrame (1 : G) (harrisBallLift I d w : M) = w := by
  funext j
  rw [harrisBallFrame_one_apply, harrisBallLift_apply_self, harrisBallLiftMatrix_castSucc_last]

/-- For a model tangent `Y`, the defect `Y - lift(frame Y)` commutes with the signature matrix at
the distinguished index. -/
theorem harrisBallLift_sub_commute {Y : M} (hY : Y ∈ (S : Submodule ℝ M)) :
    (Y - (harrisBallLift I d (harrisBallFrame (1 : G) Y) : M)) d * J =
      J * (Y - (harrisBallLift I d (harrisBallFrame (1 : G) Y) : M)) d := by
  have hσ := congrFun (mem_harrisUnitaryLieModel_iff.mp hY) d
  change signatureAdjoint (r + 1) (if d = d then r + 1 - 1 else r + 1) (Y d) = -Y d at hσ
  rw [ite_eq_left rfl, Nat.add_sub_cancel] at hσ
  change J * star (Y d) * J = -Y d at hσ
  have hrow (j : Fin r) : Y d (Fin.last r) j.castSucc = star (Y d j.castSucc (Fin.last r)) := by
    have h := congrFun₂ hσ (Fin.last r) j.castSucc
    simp [signatureMatrix, mul_diagonal, diagonal_mul, Matrix.star_apply, j.isLt] at h
    rw [← h]
    rfl
  rw [Pi.sub_apply, harrisBallLift_apply_self]
  ext a b
  simp only [signatureMatrix, mul_diagonal, diagonal_mul, Matrix.sub_apply]
  refine Fin.lastCases ?_ (fun i' => ?_) a <;> refine Fin.lastCases ?_ (fun j' => ?_) b <;>
    simp [Fin.is_lt, harrisBallFrame_one_apply, hrow]

end Langlands.Shimura
