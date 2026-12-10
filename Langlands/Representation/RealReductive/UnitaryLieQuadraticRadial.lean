import Langlands.Representation.RealReductive.UnitaryLieRootDirections

/-!
# The quadratic radial expression on a regular unitary Cartan

The inverse negative-trace coefficients are one in diagonal coordinates
and half the signature sign in each of the two real root directions.
The commutator identity converts their transverse second derivatives
into the first-order drift along the roots.
-/

open Function Langlands.Shimura MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

/-- The quadratic expression for the negative real trace pairing on the
diagonal and root-plane directions. -/
def unitaryLieTraceLaplacian (p : ι → ℕ) (f : A → ℂ) (X : A) : ℂ :=
  let H := iteratedFDeriv ℝ 2 f X
  (∑ k : ι × Fin n, H (fun _ => torusAngleMap ι n (Pi.single k 1))) +
    ∑ i : ι, ∑ a : Fin n, ∑ b : Fin n,
      if a < b then (unitaryLieRootSign (p i) a b / 2) •
        (H (fun _ => unitaryLieRootDirection p i a b 1) +
         H (fun _ => unitaryLieRootDirection p i a b Complex.I))
      else 0

/-- The coordinate Laplacian on the real Cartan angles. -/
def unitaryAngleLaplacian (Φ : Angles → ℂ) (θ : Angles) : ℂ :=
  ∑ k : ι × Fin n, iteratedFDeriv ℝ 2 Φ θ (fun _ => Pi.single k 1)

omit [Fintype ι] in
private theorem injective_imaginaryDiagonal (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k)) :
    ∀ i, Injective fun a : Fin n => (θ (i, a) : ℂ) * Complex.I := by
  intro i a b he
  exact hθ i (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he))

private theorem iteratedFDeriv_torusAngleMap_comp
    {f : A → ℂ} (θ : Angles) (j : ℕ)
    (hf : ContDiffAt ℝ (j : ℕ∞ω) f (torusAngleMap ι n θ)) (w : Fin j → Angles) :
    iteratedFDeriv ℝ j (f ∘ torusAngleMap ι n) θ w =
      iteratedFDeriv ℝ j f (torusAngleMap ι n θ)
        (fun k => torusAngleMap ι n (w k)) := by
  let L := (torusAngleMap ι n).toContinuousLinearMap
  obtain ⟨u, huo, hLt, hfs⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfs
  have hopen := huo.preimage L.continuous
  have hchain := L.iteratedFDerivWithin_comp_right hfs huo.uniqueDiffOn
    hopen.uniqueDiffOn hLt (i := j) le_rfl
  have hθu : θ ∈ L ⁻¹' u := hLt
  have hl := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f ∘ L) j hopen hθu
  have hr := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) j huo hLt
  calc
    _ = iteratedFDerivWithin ℝ j (f ∘ L) (L ⁻¹' u) θ w :=
      (congrArg (fun M : Angles [×j]→L[ℝ] ℂ => M w) hl).symm
    _ = iteratedFDerivWithin ℝ j f u (L θ) (fun k => L (w k)) :=
      congrArg (fun M : Angles [×j]→L[ℝ] ℂ => M w) hchain
    _ = _ := congrArg (fun M : A [×j]→L[ℝ] ℂ => M (fun k => L (w k))) hr

private theorem iteratedFDeriv_unitaryLieTorusOrbitGroupIntegral
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k)) (j : ℕ) (w : Fin j → Angles) :
    iteratedFDeriv ℝ j (unitaryLieTorusOrbitGroupIntegral μ F) θ w =
      iteratedFDeriv ℝ j (unitaryLieMatrixOrbitGroupIntegral μ F) (torusAngleMap ι n θ)
        (fun k => torusAngleMap ι n (w k)) := by
  let d (i : ι) (a : Fin n) : ℂ := (θ (i, a) : ℂ) * Complex.I
  have hf := (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral μ hF hS d
    (injective_imaginaryDiagonal θ hθ)).1
  exact iteratedFDeriv_torusAngleMap_comp θ j (hf.of_le (by simp)) w

private theorem invariant_hessian_of_commutators
    {f : A → ℂ} (hinv : ∀ (g : G) X, f (unitaryLieMatrixConjugation g X) = f X)
    {D B U H : A} (hf : ContDiffAt ℝ ∞ f D)
    (hB : productUnitaryInvolution ι n p B = -B) {d c : ℝ} (hd : d ≠ 0)
    (hDU : unitaryLieCommutator B D = d • U)
    (hUH : unitaryLieCommutator B U = c • H) :
    iteratedFDeriv ℝ 2 f D (fun _ => U) = (-c / d) • fderiv ℝ f D H := by
  let w : Fin 1 → A := fun _ => U
  have hf₁ := hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hz : ∀ᶠ X in 𝓝 D, fderiv ℝ f X (unitaryLieCommutator B X) = 0 :=
    (hf₁.eventually (by simp)).mono fun _ hX =>
      fderiv_apply_unitaryLieCommutator_eq_zero hinv (hX.differentiableAt (by simp)) hB
  have h : iteratedFDeriv ℝ 2 f D (Fin.snoc w (unitaryLieCommutator B D)) =
      - ∑ i : Fin 1, iteratedFDeriv ℝ 1 f D (update w i (unitaryLieCommutator B (w i))) :=
    iteratedFDeriv_snoc_eq_of_fderiv_linear_eq_zero
      (unitaryLieCommutator B) (hf.of_le (by simp)) hz w
  simp only [hDU, Fin.sum_univ_one, iteratedFDeriv_one_apply, Function.update_self] at h
  change iteratedFDeriv ℝ 2 f D (Fin.snoc w (d • U)) =
    -fderiv ℝ f D (unitaryLieCommutator B U) at h
  let J := (iteratedFDeriv ℝ 2 f D).curryRight w
  have hJ (X : A) : J X = iteratedFDeriv ℝ 2 f D (Fin.snoc w X) := rfl
  have hw : (Fin.snoc w U : Fin 2 → A) = fun _ => U := by
    funext j
    fin_cases j <;> simp [Fin.snoc, w]
  rw [← hJ, map_smul, hJ, hw, hUH, map_smul, ← neg_smul] at h
  calc
    _ = d⁻¹ • (d • iteratedFDeriv ℝ 2 f D (fun _ => U)) := by
      rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    _ = _ := by rw [h, smul_smul, div_eq_mul_inv, mul_comm]

private theorem invariant_hessian_root_plane
    {f : A → ℂ} (hinv : ∀ (g : G) X, f (unitaryLieMatrixConjugation g X) = f X)
    {θ : Angles} (hf : ContDiffAt ℝ ∞ f (torusAngleMap ι n θ))
    (hθ : ∀ i, Injective fun k => θ (i, k)) (i : ι) {a b : Fin n} (hab : a ≠ b) :
    let D := torusAngleMap ι n θ
    let d := θ (i, a) - θ (i, b)
    let U := unitaryLieRootDirection p i a b 1
    let V := unitaryLieRootDirection p i a b Complex.I
    (unitaryLieRootSign (p i) a b / 2) •
      (iteratedFDeriv ℝ 2 f D (fun _ => U) + iteratedFDeriv ℝ 2 f D (fun _ => V)) =
    (2 / d) • fderiv ℝ f D (torusAngleMap ι n (Pi.single (i, a) 1 - Pi.single (i, b) 1)) := by
  let D := torusAngleMap ι n θ
  let d := θ (i, a) - θ (i, b)
  let s := unitaryLieRootSign (p i) a b
  let U := unitaryLieRootDirection p i a b 1
  let V := unitaryLieRootDirection p i a b Complex.I
  let H := torusAngleMap ι n (Pi.single (i, a) 1 - Pi.single (i, b) 1)
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun he => hab (hθ i he))
  have hDU : unitaryLieCommutator U D = d • V := by
    change unitaryLieCommutator (unitaryLieRootDirection p i a b 1) (torusAngleMap ι n θ) = _
    rw [unitaryLieCommutator_rootDirection_torusAngleMap, mul_one]
    exact unitaryLieRootDirection_smul_real i a b d Complex.I
  have hDV : unitaryLieCommutator V D = (-d) • U := by
    change unitaryLieCommutator (unitaryLieRootDirection p i a b Complex.I) (torusAngleMap ι n θ) = _
    rw [unitaryLieCommutator_rootDirection_torusAngleMap]
    have he : (d : ℂ) * Complex.I * Complex.I = (-d) • (1 : ℂ) := by
      simp [mul_assoc, Complex.I_mul_I, Complex.real_smul]
    rw [show ((θ (i, a) - θ (i, b) : ℝ) : ℂ) * Complex.I * Complex.I = (-d) • (1 : ℂ) from he]
    exact unitaryLieRootDirection_smul_real i a b (-d) 1
  have hUV : unitaryLieCommutator V U = (2 * s) • H :=
    unitaryLieCommutator_rootDirection_imag_real i hab
  have hVU : unitaryLieCommutator U V = (-(2 * s)) • H := by
    rw [neg_smul, ← hUV]
    change V * U - U * V = -(U * V - V * U)
    rw [neg_sub]
  have hUU := invariant_hessian_of_commutators hinv hf
    (unitaryLieRootDirection_skew (p := p) i a b Complex.I) (neg_ne_zero.mpr hd) hDV hUV
  have hVV := invariant_hessian_of_commutators hinv hf
    (unitaryLieRootDirection_skew (p := p) i a b 1) hd hDU hVU
  change (s / 2) • (iteratedFDeriv ℝ 2 f D (fun _ => U) +
    iteratedFDeriv ℝ 2 f D (fun _ => V)) = (2 / d) • fderiv ℝ f D H
  rw [hUU, hVV, neg_div_neg_eq, neg_neg, ← add_smul, smul_smul]
  have hscalar : (s / 2) * (2 * s / d + 2 * s / d) = 2 / d := by
    calc
      _ = 2 * s ^ 2 / d := by ring
      _ = _ := by rw [unitaryLieRootSign_sq (p i) a b, mul_one]
  rw [hscalar]

/-- On a regular diagonal, the quadratic radial expression of an invariant
function is the angle Laplacian plus the root drift. -/
theorem unitaryLieTraceLaplacian_invariant_radial
    {f : A → ℂ} (hinv : ∀ (g : G) X, f (unitaryLieMatrixConjugation g X) = f X)
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k))
    (hf : ContDiffAt ℝ ∞ f (torusAngleMap ι n θ)) :
    let Φ := f ∘ torusAngleMap ι n
    unitaryLieTraceLaplacian p f (torusAngleMap ι n θ) =
      unitaryAngleLaplacian Φ θ + ∑ i : ι, ∑ a : Fin n, ∑ b : Fin n,
        if a < b then (2 / (θ (i, a) - θ (i, b))) •
          fderiv ℝ Φ θ (Pi.single (i, a) 1 - Pi.single (i, b) 1) else 0 := by
  dsimp only [unitaryLieTraceLaplacian, unitaryAngleLaplacian]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun k _ =>
      (iteratedFDeriv_torusAngleMap_comp θ 2 (hf.of_le (by simp)) (fun _ => Pi.single k 1)).symm
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · rw [invariant_hessian_root_plane hinv hf hθ i hab.ne]
      have h := iteratedFDeriv_torusAngleMap_comp θ 1 (hf.of_le (by simp))
        (fun _ => Pi.single (i, a) 1 - Pi.single (i, b) 1)
      simp only [iteratedFDeriv_one_apply] at h
      exact congrArg ((2 / (θ (i, a) - θ (i, b))) • ·) h.symm
    · rfl

/-- The quadratic radial expression for a Haar orbital integral. -/
theorem unitaryLieTraceLaplacian_orbital_radial
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k)) :
    let Φ := unitaryLieTorusOrbitGroupIntegral μ F
    unitaryLieTraceLaplacian p (unitaryLieMatrixOrbitGroupIntegral μ F) (torusAngleMap ι n θ) =
      unitaryAngleLaplacian Φ θ + ∑ i : ι, ∑ a : Fin n, ∑ b : Fin n,
        if a < b then (2 / (θ (i, a) - θ (i, b))) •
          fderiv ℝ Φ θ (Pi.single (i, a) 1 - Pi.single (i, b) 1) else 0 := by
  let d (i : ι) (a : Fin n) : ℂ := (θ (i, a) : ℂ) * Complex.I
  have hf := (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral μ hF hS d
    (injective_imaginaryDiagonal θ hθ)).1
  exact unitaryLieTraceLaplacian_invariant_radial
    (unitaryLieMatrixOrbitGroupIntegral_conj μ F) θ hθ hf

end

end Langlands.RealReductive
