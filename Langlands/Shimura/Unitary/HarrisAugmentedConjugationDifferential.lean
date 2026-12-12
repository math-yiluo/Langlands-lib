import Langlands.LinearAlgebra.ComplementAugmentedDeterminant
import Langlands.Shimura.Unitary.HarrisCayleyGlobalImageBound
import Langlands.Shimura.Unitary.HarrisRealConjugationDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryCompactLaplacian
import Batteries.Tactic.OpenPrivate

/-! # The differential of real conjugation with centralizer coordinates -/

noncomputable section

open Filter Function NormedSpace
open scoped BigOperators Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.BaseChange Langlands.JacquetLanglands Langlands.LinearLieGroup
open private hasFDerivAt_cayleyInverse_one from Langlands.Shimura.Unitary.HarrisRealConjugationDifferential
open private abs_det_of_involutive from Langlands.LinearAlgebra.ComplementAugmentedDeterminant

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "e" => harrisLieCoord (r + 1) I d
local notation "p" => harrisCayleyPoint (r + 1) I d
local notation "v" => harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
local notation "expG" => harrisUnitaryExp (r + 1) I d
local notation "V" => (F × E)

/-- The tangent map of the Cayley point map at the origin, in the real
Lie model. Its inverse is the tangent map of the Cayley coordinates. -/
def harrisCayleyTangentEquiv : F ≃ₗ[ℝ] S where
  toFun x := (2 : ℝ) • (e).symm x
  invFun y := (1 / 2 : ℝ) • e y
  left_inv x := by simp [smul_smul]
  right_inv y := by simp [smul_smul]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' c x := by simp [map_smul, smul_comm (2 : ℝ) c]

local notation "P" => (harrisCayleyTangentEquiv (r := r) (I := I) (d := d))

private theorem hasFDerivAt_ringInverse_one {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] :
    HasFDerivAt Ring.inverse (-(1 : R →L[ℝ] R)) 1 := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun x => by
    change -(1 * x * 1) = -x
    rw [one_mul, mul_one])

private theorem hasFDerivAt_cayleyTransform_zero {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    HasFDerivAt cayleyTransform ((2 : ℝ) • (1 : R →L[ℝ] R)) 0 := by
  have hx := (hasFDerivAt_id (𝕜 := ℝ) (0 : R)).const_sub 1
  have hi : HasFDerivAt Ring.inverse (-(1 : R →L[ℝ] R)) (1 - (0 : R)) := by
    rw [sub_zero]
    exact hasFDerivAt_ringInverse_one
  have h := ((hasFDerivAt_id (𝕜 := ℝ) (0 : R)).const_add 1).mul' (hi.comp 0 hx)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun x => by
    change (1 + (0 : R)) * (-(-(x))) + x * Ring.inverse (1 - 0) = (2 : ℝ) • x
    simp [two_smul])

theorem hasFDerivAt_harrisCayleyMatrix_zero :
    HasFDerivAt (fun x : F => v (p x))
      ((S).subtypeL.comp (P).toLinearMap.toContinuousLinearMap) 0 := by
  let A := (S).subtypeL.comp (e).symm.toContinuousLinearMap
  have hC : HasFDerivAt cayleyTransform ((2 : ℝ) • (1 : M →L[ℝ] M)) (A 0) := by
    rw [map_zero]
    exact hasFDerivAt_cayleyTransform_zero
  refine ((hC.comp (0 : F) A.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_harrisCayleyDomain.mem_nhds
    (zero_mem_harrisCayleyDomain (n := r + 1) (I := I) (d := d))] with x hx
  exact harrisUnitaryMatrix_harrisCayleyPoint hx

private theorem hasFDerivAt_harrisCayleyMatrix_inv_zero :
    HasFDerivAt (fun x : F => v (p x)⁻¹)
      (-((S).subtypeL.comp (P).toLinearMap.toContinuousLinearMap)) 0 := by
  have hI : HasFDerivAt Ring.inverse (-(1 : M →L[ℝ] M)) (v (p (0 : F))) := by
    rw [harrisCayleyPoint_zero]
    exact hasFDerivAt_ringInverse_one
  refine ((hI.comp (0 : F) hasFDerivAt_harrisCayleyMatrix_zero).congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => (Ring.inverse_unit (p x).val).symm

/-- Conjugate the Cartan point and record the coordinates of the conjugator
for the left Cartan action. -/
def harrisAugmentedConjugation (τ : E → G) (ρ : G → E) (x : G × E) : G × E :=
  (x.1⁻¹ * τ x.2 * x.1, ρ x.1)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 850000 in
private theorem hasFDerivAt_product_cayleyConj_matrix (τ : E → G) (U : E →L[ℝ] S)
    (g : G) (a : E) (hτ : ∀ δ, τ (δ + a) = expG (U δ) * τ a) :
    let y := g⁻¹ * τ a * g
    let T := (harrisLieAdInv (r + 1) I d (g * y)).toContinuousLinearMap.comp U
    let X := (P).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F E)
    let Y := T.comp (ContinuousLinearMap.snd ℝ F E)
    let D := LinearMap.toContinuousLinearMap (harrisUnitaryAdjointDefect y⁻¹)
    HasFDerivAt (fun x : V => v (y⁻¹ * ((g * p x.1)⁻¹ * τ x.2 * (g * p x.1))))
      ((S).subtypeL.comp (Y - D.comp X)) (0, a) := by
  let y := g⁻¹ * τ a * g
  let T := (harrisLieAdInv (r + 1) I d (g * y)).toContinuousLinearMap.comp U
  let X := (P).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F E)
  let Y := T.comp (ContinuousLinearMap.snd ℝ F E)
  let D := LinearMap.toContinuousLinearMap (harrisUnitaryAdjointDefect y⁻¹)
  change HasFDerivAt _ ((S).subtypeL.comp (Y - D.comp X)) (0, a)
  have hτ' (b : E) : τ b = expG (U (b - a)) * τ a := by
    rw [← hτ, sub_add_cancel]
  have hconj (x : V) :
      y⁻¹ * ((g * p x.1)⁻¹ * τ x.2 * (g * p x.1)) =
      (y⁻¹ * (p x.1)⁻¹ * y) * expG (T (x.2 - a)) * p x.1 := by
    change _ = _ * expG (harrisLieAdInv (r + 1) I d (g * y) (U (x.2 - a))) * _
    rw [harrisUnitaryExp_adInv, hτ']
    dsimp only [y]
    group
  have hf := hasFDerivAt_harrisCayleyMatrix_zero (r := r) (I := I) (d := d)
  have hi := hasFDerivAt_harrisCayleyMatrix_inv_zero (r := r) (I := I) (d := d)
  have hFst : HasFDerivAt (Prod.fst : V → F) (ContinuousLinearMap.fst ℝ F E) (0, a) :=
    hasFDerivAt_fst
  have hSnd : HasFDerivAt (Prod.snd : V → E) (ContinuousLinearMap.snd ℝ F E) (0, a) :=
    hasFDerivAt_snd
  have hfX := hf.comp ((0 : F), a) hFst
  have hiX := hi.comp ((0 : F), a) hFst
  have hZ := T.hasFDerivAt.comp ((0 : F), a) (hSnd.sub_const a)
  have hZ' := (S).subtypeL.hasFDerivAt.comp ((0 : F), a) hZ
  have hExp : HasFDerivAt exp (1 : M →L[ℝ] M) (T (a - a) : M) := by
    rw [sub_self, map_zero]
    exact hasFDerivAt_exp_zero
  have hY := hExp.comp ((0 : F), a) hZ'
  have h := (((hiX.const_mul (v y⁻¹)).mul_const' (v y)).mul' hY).mul' hfX
  refine (h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)
  · change (v y⁻¹ * v (p (0 : F))⁻¹ * v y * exp (T (a - a) : M)) * (X x : M) +
        (v y⁻¹ * v (p (0 : F))⁻¹ * v y * (Y x : M) +
          v y⁻¹ * (-(X x : M)) * v y * exp (T (a - a) : M)) * v (p (0 : F)) =
        (↑(Y x - D (X x)) : M)
    have hunit : v y⁻¹ * v y = 1 := by
      change (↑(y.val⁻¹ * y.val) : M) = 1
      rw [inv_mul_cancel]
      rfl
    have hD (z : S) : (D z : M) = v y⁻¹ * (z : M) * v y - z := by
      change (↑(harrisUnitaryLieModelAd y⁻¹ z - z) : M) = _
      rw [Submodule.coe_sub, coe_harrisUnitaryLieModelAd, inv_inv]
    rw [Submodule.coe_sub, hD]
    simp only [harrisCayleyPoint_zero, inv_one, show v (1 : G) = 1 from rfl, mul_one,
      sub_self, map_zero, Submodule.coe_zero, exp_zero, hunit, one_mul]
    noncomm_ring
  · change v (y⁻¹ * ((g * p x.1)⁻¹ * τ x.2 * (g * p x.1))) =
      (v y⁻¹ * v (p x.1)⁻¹ * v y) * exp (T (x.2 - a) : M) * v (p x.1)
    rw [hconj]
    rw [← harrisUnitaryMatrix_exp]
    rfl

/-- In the translated Cayley chart the first component differentiates to the
negative adjoint defect in the conjugator direction and the Cartan tangent
in the parameter direction. The second component reads the gauge derivative. -/
def HarrisAugmentedConjugationDifferentialStatement : Prop :=
  ∀ (τ : E → G) (U : E →L[ℝ] S) (ρ : G → E) (g : G) (a : E) (B : F →L[ℝ] E),
    (∀ δ, τ (δ + a) = expG (U δ) * τ a) →
    HasFDerivAt (fun x => ρ (g * p x)) B 0 →
    let y := g⁻¹ * τ a * g
    let T := (harrisLieAdInv (r + 1) I d (g * y)).toContinuousLinearMap.comp U
    let X := (P).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F E)
    let Y := T.comp (ContinuousLinearMap.snd ℝ F E)
    let D := LinearMap.toContinuousLinearMap (harrisUnitaryAdjointDefect y⁻¹)
    let A := ((P).symm.toLinearMap.toContinuousLinearMap.comp (Y - D.comp X)).prod
      (B.comp (ContinuousLinearMap.fst ℝ F E))
    HasFDerivAt (harrisCenteredCayleyMap (harrisAugmentedConjugation τ ρ) (g, a)) A (0, a)

omit [FiniteDimensional ℝ E] in
theorem harrisAugmentedConjugationDifferential :
    HarrisAugmentedConjugationDifferentialStatement (r := r) (I := I) (d := d) (E := E) := by
  intro τ U ρ g a B hτ hρ
  let y := g⁻¹ * τ a * g
  let T := (harrisLieAdInv (r + 1) I d (g * y)).toContinuousLinearMap.comp U
  let X := (P).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F E)
  let Y := T.comp (ContinuousLinearMap.snd ℝ F E)
  let D := LinearMap.toContinuousLinearMap (harrisUnitaryAdjointDefect y⁻¹)
  let A := Y - D.comp X
  let ψ := fun x : V => v (y⁻¹ * ((g * p x.1)⁻¹ * τ x.2 * (g * p x.1)))
  have hψ : HasFDerivAt ψ ((S).subtypeL.comp A) (0, a) :=
    hasFDerivAt_product_cayleyConj_matrix τ U g a hτ
  have hψ₀ : ψ (0, a) = 1 := by
    change v (y⁻¹ * ((g * p (0 : F))⁻¹ * τ a * (g * p (0 : F)))) = 1
    rw [harrisCayleyPoint_zero, mul_one, ← show y = g⁻¹ * τ a * g from rfl, inv_mul_cancel]
    rfl
  have hI : HasFDerivAt cayleyInverse ((1 / 2 : ℝ) • (1 : M →L[ℝ] M)) (ψ (0, a)) := by
    rw [hψ₀]
    exact hasFDerivAt_cayleyInverse_one
  let C := (e).toContinuousLinearMap.comp (subspaceProj S)
  have hFirst := C.hasFDerivAt.comp ((0 : F), a) (hI.comp ((0 : F), a) hψ)
  have hFirst' : HasFDerivAt (C ∘ cayleyInverse ∘ ψ)
      ((P).symm.toLinearMap.toContinuousLinearMap.comp A) ((0 : F), a) := by
    refine hFirst.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    change e (subspaceProj S (↑((1 / 2 : ℝ) • A x) : M)) = (1 / 2 : ℝ) • e (A x)
    rw [subspaceProj_coe, map_smul]
  have hFst : HasFDerivAt (Prod.fst : V → F) (ContinuousLinearMap.fst ℝ F E) (0, a) :=
    hasFDerivAt_fst
  have hSecond : HasFDerivAt ((fun x : F => ρ (g * p x)) ∘ (Prod.fst : V → F))
      (B.comp (ContinuousLinearMap.fst ℝ F E)) (0, a) :=
    hρ.comp ((0 : F), a) hFst
  exact hFirst'.prodMk hSecond

set_option maxHeartbeats 600000 in
private theorem abs_det_cayley_augmentation (D : Module.End ℝ S) (h : IsCompl D.ker D.range)
    (T : E →L[ℝ] S) (B : F →L[ℝ] E) (j : E ≃ₗ[ℝ] D.ker)
    (hT : ∀ δ, T δ = (j δ : S)) (hB : ∀ δ, B ((P).symm (T δ)) = δ) :
    let X := (P).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F E)
    let Y := T.comp (ContinuousLinearMap.snd ℝ F E)
    let A := ((P).symm.toLinearMap.toContinuousLinearMap.comp
      (Y - (LinearMap.toContinuousLinearMap D).comp X)).prod (B.comp (ContinuousLinearMap.fst ℝ F E))
    |A.det| = |(D.ker.projection D.range h - D).det| := by
  let X := (P).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F E)
  let Y := T.comp (ContinuousLinearMap.snd ℝ F E)
  let A := ((P).symm.toLinearMap.toContinuousLinearMap.comp
    (Y - (LinearMap.toContinuousLinearMap D).comp X)).prod (B.comp (ContinuousLinearMap.fst ℝ F E))
  change |A.det| = _
  let B' := B.toLinearMap.comp (P).symm.toLinearMap
  let Q := D.ker.subtype.comp j.toLinearMap
  have hQ (δ : E) : Q δ = T δ := (hT δ).symm
  have hB' (δ : E) : B' (Q δ) = δ := by
    change B ((P).symm (Q δ)) = δ
    rw [hQ]
    exact hB δ
  let fst := LinearMap.fst ℝ S E
  let snd := LinearMap.snd ℝ S E
  let N := (D.comp fst + Q.comp snd).prod (B'.comp fst)
  let N' := (T.toLinearMap.comp snd - D.comp fst).prod (B'.comp fst)
  have hN : |N.det| = |(D.ker.projection D.range h - D).det| :=
    complementAugmentedDeterminant D h j B' hB'
  let F₁ := (-fst).prod snd
  let F₂ := fst.prod (-snd)
  have hF₁ (x : S × E) : F₁ x = (-x.1, x.2) := rfl
  have hF₂ (x : S × E) : F₂ x = (x.1, -x.2) := rfl
  have hF₁' : F₁.comp F₁ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change F₁ (F₁ x) = x
    simp [hF₁]
  have hF₂' : F₂.comp F₂ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change F₂ (F₂ x) = x
    simp [hF₂]
  have hN' : N' = F₁.comp (N.comp F₂) := by
    apply LinearMap.ext
    intro x
    change (T x.2 - D x.1, B' x.1) = F₁ (N (F₂ x))
    rw [hF₁, hF₂]
    change (T x.2 - D x.1, B' x.1) = (-(D x.1 + Q (-x.2)), B' x.1)
    rw [map_neg, hQ, ← sub_eq_add_neg, neg_sub]
  let P' : V ≃ₗ[ℝ] S × E := (P).prodCongr (LinearEquiv.refl ℝ E)
  have hA : A.toLinearMap = P'.symm.toLinearMap.comp (N'.comp P'.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change ((P).symm (T x.2 - D (P x.1)), B x.1) =
      ((P).symm (T x.2 - D (P x.1)), B ((P).symm (P x.1)))
    rw [LinearEquiv.symm_apply_apply]
  change |A.toLinearMap.det| = _
  have hC := LinearMap.det_conj N' P'.symm
  rw [LinearEquiv.symm_symm] at hC
  rw [hA, hC, hN', LinearMap.det_comp, LinearMap.det_comp, abs_mul,
    abs_mul, abs_det_of_involutive F₁ hF₁', abs_det_of_involutive F₂ hF₂', one_mul, mul_one]
  exact hN

/-- If the Cartan tangents span the centralizer and the gauge reads their
coordinates, the augmented map has absolute centered Jacobian equal to the
product of the absolute real-place Weyl discriminants. -/
def HarrisAugmentedConjugationJacobianStatement : Prop :=
  have := ‹FiniteDimensional ℝ E›;
  ∀ (τ : E → G) (U : E →L[ℝ] S) (ρ : G → E) (g : G) (a : E) (B : F →L[ℝ] E),
    (∀ δ, τ (δ + a) = expG (U δ) * τ a) →
    HasFDerivAt (fun x => ρ (g * p x)) B 0 →
    let y := g⁻¹ * τ a * g
    let T := (harrisLieAdInv (r + 1) I d (g * y)).toContinuousLinearMap.comp U
    let D := harrisUnitaryAdjointDefect y⁻¹
    (∀ j, IsRegularSemisimple (harrisUnitaryComponentUnit y⁻¹ j)) →
    (∃ j : E ≃ₗ[ℝ] D.ker, ∀ δ, T δ = (j δ : S)) →
    (∀ δ, B ((P).symm (T δ)) = δ) →
    ∃ A : V →L[ℝ] V, HasFDerivAt
      (harrisCenteredCayleyMap (harrisAugmentedConjugation τ ρ) (g, a)) A (0, a) ∧
      |A.det| = ∏ j, ‖weylDiscriminant (harrisUnitaryComponentUnit y⁻¹ j)‖

theorem harrisAugmentedConjugationJacobian :
    HarrisAugmentedConjugationJacobianStatement (r := r) (I := I) (d := d) (E := E) := by
  intro τ U ρ g a B hτ hρ y T D hy hT hB
  obtain ⟨j, hj⟩ := hT
  let h := isCompl_ker_range_harrisUnitaryAdjointDefect y⁻¹ hy
  refine ⟨_, harrisAugmentedConjugationDifferential τ U ρ g a B hτ hρ, ?_⟩
  rw [abs_det_cayley_augmentation D h T B j hj hB]
  have hW := harrisWeylDeterminant y⁻¹ hy
  change (((D.ker.projection D.range h - D).det : ℝ) : ℂ) = _ at hW
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hW, norm_prod]

end Langlands.Shimura
