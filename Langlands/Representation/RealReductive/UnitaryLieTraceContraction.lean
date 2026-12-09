import Langlands.Representation.RealReductive.UnitaryLieQuadraticRadial
import Langlands.Representation.RealReductive.UnitaryLieCartanCommutator
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure

/-!
# Negative-trace contraction on the signature-skew algebra

An entrywise reconstruction from the negative real trace pairing identifies the
diagonal and root-plane contraction with the inverse of the trace form.
-/

open Function Langlands.Shimura Matrix
open scoped BigOperators Classical Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Hessian" => A [×2]→L[ℝ] ℂ
local notation "Directions" => (ι × Fin n) ⊕ (ι × Fin n × Fin n × Bool)

open private ofReal_unitaryLieRootSign from
  Langlands.Representation.RealReductive.UnitaryLieRootDirections
open private diagonal_eq_imaginary_of_skew from
  Langlands.Representation.RealReductive.UnitaryLieCartanCommutator
open private unitaryMatrices_inv from
  Langlands.Representation.RealReductive.UnitaryRegularOrbital

omit [Fintype ι] in
private theorem skew_reverse_entry {X : A} (hX : productUnitaryInvolution ι n p X = -X)
    (i : ι) (a b : Fin n) :
    X i b a = -(unitaryLieRootSign (p i) a b : ℂ) * star (X i a b) := by
  have h := congrArg (fun Y : A => Y i b a) hX
  change signatureAdjoint n (p i) (X i) b a = -X i b a at h
  rw [ComplexMatrix.signatureAdjoint_entry] at h
  rw [ofReal_unitaryLieRootSign]
  calc
    _ = -((if b.val < p i then 1 else -1) * star (X i a b) *
        (if a.val < p i then 1 else -1)) := by rw [h, neg_neg]
    _ = _ := by ring

private theorem productTraceForm_single_block (X : A) (i : ι)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    productTraceForm ι n X (Pi.single i Y) = (X i * Y).trace.re := by
  rw [productTraceForm_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero, Matrix.trace_zero, Complex.zero_re]
  · simp

omit [Fintype ι] in
private theorem torusAngleDirection_eq_single (i : ι) (a : Fin n) :
    torusAngleMap ι n (Pi.single (i, a) 1) = Pi.single i (Matrix.single a a Complex.I) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same, torusAngleMap_apply, ← Matrix.diagonal_single]
    congr 1
    funext b
    by_cases h : b = a <;> simp [h]
  · rw [Pi.single_eq_of_ne hj, torusAngleMap_apply, ← Matrix.diagonal_zero]
    congr 1
    funext b
    simp [hj]

private theorem neg_trace_angleDirection (X : A) (i : ι) (a : Fin n) :
    -productTraceForm ι n X (torusAngleMap ι n (Pi.single (i, a) 1)) = (X i a a).im := by
  rw [torusAngleDirection_eq_single, productTraceForm_single_block,
    Matrix.trace_mul_comm, Matrix.trace_single_mul]
  simp [smul_eq_mul, Complex.mul_re]

private theorem neg_trace_rootDirection {X : A} (hX : productUnitaryInvolution ι n p X = -X)
    (i : ι) (a b : Fin n) (z : ℂ) :
    -productTraceForm ι n X (unitaryLieRootDirection p i a b z) =
      2 * unitaryLieRootSign (p i) a b * (z.re * (X i a b).re + z.im * (X i a b).im) := by
  rw [unitaryLieRootDirection_eq_single, productTraceForm_single_block,
    Matrix.trace_mul_comm, sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul,
    skew_reverse_entry hX i a b]
  simp only [smul_eq_mul, Complex.star_def,
    Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [Fintype ι] in
private theorem split_rootDirection (i : ι) (a b : Fin n) (z : ℂ) :
    z.re • unitaryLieRootDirection p i a b 1 + z.im • unitaryLieRootDirection p i a b Complex.I =
      unitaryLieRootDirection p i a b z := by
  rw [← unitaryLieRootDirection_smul_real, ← unitaryLieRootDirection_smul_real]
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp [Complex.real_smul]
  let U (w : ℂ) : A := Pi.single i (Matrix.single a b w)
  have hadd (x y : ℂ) : U (x + y) = U x + U y := by
    simp [U, Matrix.single_add, Pi.single_add]
  let σ := productUnitaryInvolution ι n p
  calc
    _ = unitaryLieRootDirection p i a b (z.re • 1 + z.im • Complex.I) := by
      change U _ - σ (U _) + (U _ - σ (U _)) = U (_ + _) - σ (U (_ + _))
      rw [hadd, AlgebraInvolution.apply_add]
      abel
    _ = _ := congrArg (unitaryLieRootDirection p i a b) hz

private def traceDirection (p : ι → ℕ) : Directions → A
  | .inl k => torusAngleMap ι n (Pi.single k 1)
  | .inr (i, a, b, t) => unitaryLieRootDirection p i a b (if t then 1 else Complex.I)

private def traceWeight (p : ι → ℕ) : Directions → ℝ
  | .inl _ => 1
  | .inr (i, a, b, _) => if a < b then unitaryLieRootSign (p i) a b / 2 else 0

private theorem diagonal_reconstruction (X : A) :
    (∑ k : ι × Fin n, (X k.1 k.2 k.2).im • torusAngleMap ι n (Pi.single k 1)) =
      torusAngleMap ι n (unitaryCartanAngles X) := by
  simp only [← map_smul, ← _root_.map_sum]
  congr 1
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private theorem root_reconstruction_apply (X : A) (j : ι) (c d : Fin n) :
    (∑ i : ι, ∑ a : Fin n, ∑ b : Fin n,
      if a < b then unitaryLieRootDirection p i a b (X i a b) else 0) j c d =
      (if c < d then X j c d else 0) -
        (if d < c then (unitaryLieRootSign (p j) d c : ℂ) * star (X j d c) else 0) := by
  simp only [Finset.sum_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_single j]
  · have hs (a b : Fin n) :
        (if a < b then unitaryLieRootDirection p j a b (X j a b) else 0) j c d =
          (if a < b then Matrix.single a b (X j a b) c d else 0) -
          (if a < b then Matrix.single b a
            ((unitaryLieRootSign (p j) a b : ℂ) * star (X j a b)) c d else 0) := by
      by_cases hab : a < b <;> simp [hab, unitaryLieRootDirection_eq_single]
    simp_rw [hs, Finset.sum_sub_distrib, Matrix.single_apply, ite_and]
    congr 1
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ha]
      · simp
    · rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ha]
      · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a < b <;>
      simp [hab, unitaryLieRootDirection_eq_single, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

private theorem trace_reconstruction {X : A} (hX : productUnitaryInvolution ι n p X = -X) :
    (∑ j : Directions, (traceWeight p j * -productTraceForm ι n X (traceDirection p j)) •
      traceDirection p j) = X := by
  rw [Fintype.sum_sum_type]
  have hdiag :
      (∑ k : ι × Fin n, (traceWeight p (.inl k) *
          -productTraceForm ι n X (traceDirection p (.inl k))) • traceDirection p (.inl k)) =
        torusAngleMap ι n (unitaryCartanAngles X) := by
    rw [← diagonal_reconstruction X]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, a⟩ _
    simp only [traceWeight, traceDirection, one_mul, neg_trace_angleDirection]
  rw [hdiag]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, traceDirection, traceWeight, ite_true,
    Bool.false_eq_true, ite_false]
  have hroot (i : ι) (a b : Fin n) :
      ((if a < b then unitaryLieRootSign (p i) a b / 2 else 0) *
          -productTraceForm ι n X (unitaryLieRootDirection p i a b 1)) •
          unitaryLieRootDirection p i a b 1 +
        ((if a < b then unitaryLieRootSign (p i) a b / 2 else 0) *
          -productTraceForm ι n X (unitaryLieRootDirection p i a b Complex.I)) •
          unitaryLieRootDirection p i a b Complex.I =
        if a < b then unitaryLieRootDirection p i a b (X i a b) else 0 := by
    rw [neg_trace_rootDirection hX, neg_trace_rootDirection hX]
    by_cases hab : a < b
    · have h (x : ℝ) :
          unitaryLieRootSign (p i) a b / 2 * (2 * unitaryLieRootSign (p i) a b * x) = x := by
        calc
          _ = unitaryLieRootSign (p i) a b ^ 2 * x := by ring
          _ = x := by rw [unitaryLieRootSign_sq, one_mul]
      simp only [hab, ite_true, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        one_mul, zero_mul, add_zero, zero_add, h, split_rootDirection]
    · simp only [hab, ite_false, zero_mul, zero_smul, zero_add]
  simp_rw [hroot]
  ext i a b
  rw [Pi.add_apply, Matrix.add_apply, torusAngleMap_apply, root_reconstruction_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [Matrix.diagonal_apply_ne _ hab.ne, hab, not_lt_of_gt hab]
  · simp only [lt_irrefl, ite_false, sub_self, add_zero, Matrix.diagonal_apply_eq,
      unitaryCartanAngles]
    exact (diagonal_eq_imaginary_of_skew hX i a).symm
  · simp only [Matrix.diagonal_apply_ne _ hba.ne', not_lt_of_gt hba, hba, ite_true,
      ite_false, zero_sub, zero_add]
    simpa only [neg_mul] using (skew_reverse_entry hX i b a).symm

/-- Contraction of a real bilinear second derivative against the inverse
negative trace form on the signature-skew subspace. -/
def unitaryLieTraceContraction (p : ι → ℕ) : Hessian →L[ℝ] ℂ :=
  ∑ j : Directions, traceWeight p j •
    ContinuousMultilinearMap.apply ℝ _ _ (fun _ => traceDirection p j)

private theorem unitaryLieTraceContraction_apply (H : Hessian) :
    unitaryLieTraceContraction p H =
      ∑ j : Directions, traceWeight p j • H (fun _ => traceDirection p j) := by
  simp only [unitaryLieTraceContraction, _root_.sum_apply, _root_.smul_apply]
  rfl

theorem unitaryLieTraceLaplacian_eq_traceContraction (F : A → ℂ) (X : A) :
    unitaryLieTraceLaplacian p F X =
      unitaryLieTraceContraction p (iteratedFDeriv ℝ 2 F X) := by
  refine Eq.trans ?_ (unitaryLieTraceContraction_apply (p := p) (iteratedFDeriv ℝ 2 F X)).symm
  rw [Fintype.sum_sum_type]
  simp only [unitaryLieTraceLaplacian, traceWeight, traceDirection, one_smul,
    Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  congr 1
  refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, ite_true, smul_add]
    rfl
  · simp only [hab, ite_false, zero_smul, zero_add]

omit [Fintype ι] in
private theorem traceDirection_skew (j : Directions) :
    productUnitaryInvolution ι n p (traceDirection p j) = -traceDirection p j := by
  rcases j with k | ⟨i, a, b, t⟩
  · have h := (torusAngleMap_mem_centralizerLie ι n p 0 (Pi.single k 1)).1
    change traceDirection p (.inl k) + productUnitaryInvolution ι n p
      (traceDirection p (.inl k)) = 0 at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  · exact unitaryLieRootDirection_skew i a b _

private theorem unitaryLieMatrixConjugation_skew (g : G) {X : A}
    (hX : productUnitaryInvolution ι n p X = -X) :
    productUnitaryInvolution ι n p (unitaryLieMatrixConjugation g X) =
      -unitaryLieMatrixConjugation g X := by
  let σ := productUnitaryInvolution ι n p
  change σ (unitaryMatrices ι n p g⁻¹ * X * unitaryMatrices ι n p g) =
    -(unitaryMatrices ι n p g⁻¹ * X * unitaryMatrices ι n p g)
  rw [σ.apply_mul, σ.apply_mul, ← unitaryMatrices_inv g, ← unitaryMatrices_inv g⁻¹, inv_inv, hX]
  simp only [neg_mul, mul_neg, mul_assoc]

private theorem unitaryLieMatrixConjugation_inverse (g : G) (X : A) :
    unitaryLieMatrixConjugation g (unitaryLieMatrixConjugation g⁻¹ X) = X := by
  let u : Aˣ := g.val
  change (↑(u⁻¹) : A) * ((↑((u⁻¹)⁻¹) : A) * X * (↑(u⁻¹) : A)) * (↑u : A) = X
  rw [inv_inv, ← mul_assoc (↑(u⁻¹) : A), ← mul_assoc (↑(u⁻¹) : A),
    Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]

private theorem productTraceForm_conjugation_shift (g : G) (X Y : A) :
    productTraceForm ι n (unitaryLieMatrixConjugation g X) Y =
      productTraceForm ι n X (unitaryLieMatrixConjugation g⁻¹ Y) := by
  calc
    _ = productTraceForm ι n (unitaryLieMatrixConjugation g X)
        (unitaryLieMatrixConjugation g (unitaryLieMatrixConjugation g⁻¹ Y)) := by
      rw [unitaryLieMatrixConjugation_inverse]
    _ = _ := productTraceForm_conj ι n (g⁻¹ : G).val X (unitaryLieMatrixConjugation g⁻¹ Y)

/-- Simultaneous conjugation in the two slots preserves the contraction. -/
theorem unitaryLieTraceContraction_conj (H : Hessian) (g : G) :
    unitaryLieTraceContraction p (H.compContinuousLinearMap fun _ => unitaryLieMatrixConjugation g) =
      unitaryLieTraceContraction p H := by
  let B : A →L[ℝ] A →L[ℝ] ℂ :=
    (continuousMultilinearCurryFin1 ℝ A ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      H.curryLeft
  let L : A →L[ℝ] A := unitaryLieMatrixConjugation g
  let e : Directions → A := traceDirection p
  let w : Directions → ℝ := traceWeight p
  let b (X Y : A) := -productTraceForm ι n X Y
  have hdiag (X : A) : B X X = H (fun _ => X) := by
    change H (Fin.cons X (Fin.snoc 0 X)) = H (fun _ => X)
    apply congrArg (fun v => H v)
    funext j
    fin_cases j <;> rfl
  have hx (j : Directions) : (∑ k : Directions, (w k * b (L (e j)) (e k)) • e k) = L (e j) :=
    trace_reconstruction (unitaryLieMatrixConjugation_skew g (traceDirection_skew j))
  have hy (k : Directions) : (∑ j : Directions, (w j * b (L (e j)) (e k)) • L (e j)) = e k := by
    have hb (j : Directions) : b (L (e j)) (e k) =
        b (unitaryLieMatrixConjugation g⁻¹ (e k)) (e j) := by
      dsimp only [b, L]
      rw [productTraceForm_conjugation_shift]
      congr 1
      simp only [productTraceForm_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm]
    simp only [hb, ← map_smul, ← _root_.map_sum]
    rw [show (∑ j : Directions, (w j * b (unitaryLieMatrixConjugation g⁻¹ (e k)) (e j)) • e j) =
        unitaryLieMatrixConjugation g⁻¹ (e k) from
      trace_reconstruction (unitaryLieMatrixConjugation_skew g⁻¹ (traceDirection_skew k))]
    exact unitaryLieMatrixConjugation_inverse g (e k)
  rw [unitaryLieTraceContraction_apply, unitaryLieTraceContraction_apply]
  calc
    _ = ∑ j : Directions, w j • B (L (e j)) (L (e j)) := by
      simp only [hdiag, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rfl
    _ = ∑ j : Directions, ∑ k : Directions, w j •
        ((w k * b (L (e j)) (e k)) • B (e k) (L (e j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        _ = w j • B (∑ k : Directions, (w k * b (L (e j)) (e k)) • e k) (L (e j)) := by
          rw [hx]
        _ = _ := by
          simp only [_root_.map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
            Finset.smul_sum]
    _ = ∑ k : Directions, w k • B (e k)
        (∑ j : Directions, (w j * b (L (e j)) (e k)) • L (e j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [_root_.map_sum, map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, smul_smul, mul_left_comm]
    _ = _ := by simp only [hy, hdiag]; rfl

end

end Langlands.RealReductive
