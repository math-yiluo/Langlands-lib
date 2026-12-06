import Langlands.Group.GL.DiagonalLevi
import Langlands.Group.GL.SemistandardStandardizationProof
import Langlands.Shimura.Unitary.Domain
import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The Weyl group of the diagonal torus of a signature unitary group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open GeneralLinear GeneralLinear.BlockShape
open scoped ComplexConjugate Matrix

variable {n r : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => signatureUnitary n r
local notation "D" => blockScalar (singletons n) ℂ
local notation "P" => permutation n ℂ
local notation "J" => signatureMatrix n r

/-- The diagonal unitary subgroup for the standard signature form. -/
def signatureDiagonalTorus (n r : ℕ) : Subgroup (signatureUnitary n r) :=
  ((singletons n).blockScalar ℂ).range.comap (signatureUnitary n r).subtype

local notation "T" => signatureDiagonalTorus n r
local notation "N" => Subgroup.normalizer (signatureDiagonalTorus n r : Set (signatureUnitary n r))

private theorem mem_signatureDiagonalTorus_iff (g : U) :
    g ∈ T ↔ ∃ a : Fin n → ℂˣ, D a = (g : Mˣ) := Iff.rfl

private theorem blockScalar_val (a : Fin n → ℂˣ) :
    (D a : M) = Matrix.diagonal (fun i => (a i : ℂ)) := by
  ext i j
  simpa only [Matrix.diagonal_apply] using singletons_blockScalar_apply ℂ a i j

private def coordinateSign (j : Fin n) (i : Fin n) : ℂˣ :=
  if i = j then -1 else 1

private def coordinateReflection (j : Fin n) : U :=
  ⟨D (coordinateSign j), by
    rw [signatureUnitary, AlgebraInvolution.mem_unitary_iff, blockScalar_val,
      signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases h : i = j <;> simp [coordinateSign, h]⟩

private theorem coordinateReflection_mem (j : Fin n) : coordinateReflection (r := r) j ∈ T :=
  (mem_signatureDiagonalTorus_iff _).mpr ⟨coordinateSign j, rfl⟩

private def MonomialSupport (g : Mˣ) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, g.val i j ≠ 0 ↔ i = w j

private theorem MonomialSupport.unique {g : Mˣ} {w v : Equiv.Perm (Fin n)}
    (hg : MonomialSupport g w) (hv : MonomialSupport g v) : w = v := by
  apply Equiv.ext
  intro j
  exact (hv (w j) j).mp ((hg (w j) j).mpr rfl)

private theorem exists_monomialSupport (g : N) :
    ∃ w, MonomialSupport (g.val : Mˣ) w := by
  obtain ⟨w, hw⟩ := exists_permutation_nonzero_entries (g.val : Mˣ)
  refine ⟨w, fun i j => ⟨?_, fun hij => hij ▸ hw j⟩⟩
  intro hij
  obtain ⟨a, ha⟩ := (mem_signatureDiagonalTorus_iff _).mp
    (((Subgroup.mem_normalizer_iff.mp g.property) (coordinateReflection j)).mp
      (coordinateReflection_mem j))
  change D a = (g.val : Mˣ) * D (coordinateSign j) * (g.val : Mˣ)⁻¹ at ha
  have hcomm : ((g.val : Mˣ) : M) * (D (coordinateSign j) : M) =
      (D a : M) * ((g.val : Mˣ) : M) := by
    have h := congrArg (fun z : Mˣ => (z * (g.val : Mˣ)).val) ha
    simpa [mul_assoc] using h.symm
  have hentry (k : Fin n) (hk : ((g.val : Mˣ) : M) i k ≠ 0) :
      (coordinateSign j k : ℂ) = a i := by
    have h : (((g.val : Mˣ) : M) * (D (coordinateSign j) : M)) i k =
        ((D a : M) * ((g.val : Mˣ) : M)) i k :=
      congrArg (fun X : M => X i k) hcomm
    rw [blockScalar_val, blockScalar_val, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    exact mul_left_cancel₀ hk (h.trans (mul_comm _ _))
  have hchosen := hentry (w.symm i) (by simpa using hw (w.symm i))
  have htarget := hentry j hij
  have hcol : w.symm i = j := by
    by_contra hne
    have h := hchosen.trans htarget.symm
    norm_num [coordinateSign, hne] at h
  exact w.symm_apply_eq.mp hcol

private theorem MonomialSupport.mul_entry {a b : Mˣ} {v : Equiv.Perm (Fin n)}
    (hb : MonomialSupport b v) (i j : Fin n) :
    (a * b).val i j = a.val i (v j) * b.val (v j) j := by
  change (a.val * b.val) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (v j)]
  · intro k _ hne
    rw [not_ne_iff.mp (mt (hb k j).mp hne), mul_zero]
  · simp

/-- The permutation of the coordinate lines induced by a real normalizer element. -/
def signatureNormalizerPermutation (n r : ℕ) :
    Subgroup.normalizer (signatureDiagonalTorus n r : Set (signatureUnitary n r)) →*
      Equiv.Perm (Fin n) where
  toFun g := (exists_monomialSupport g).choose
  map_one' := ((exists_monomialSupport (n := n) (r := r) 1).choose_spec).unique
    (by intro i j; simp [Matrix.one_apply])
  map_mul' g h := by
    have hg := (exists_monomialSupport g).choose_spec
    have hh := (exists_monomialSupport h).choose_spec
    apply ((exists_monomialSupport (g * h)).choose_spec).unique
    intro i j
    change (((g.val : (Matrix (Fin n) (Fin n) ℂ)ˣ) *
      (h.val : (Matrix (Fin n) (Fin n) ℂ)ˣ)).val i j ≠ 0) ↔ _
    rw [hh.mul_entry, mul_ne_zero_iff, and_iff_left ((hh _ _).mpr rfl)]
    exact hg i _

/-- The permutation of the normalizer element describes its nonzero entries. -/
theorem signatureNormalizerPermutation_support (g : N) (i j : Fin n) :
    ((g.val : Mˣ) : M) i j ≠ 0 ↔ i = signatureNormalizerPermutation n r g j :=
  (exists_monomialSupport g).choose_spec i j

/-- Conjugation by a real normalizer element permutes the entries of every complex
diagonal point by the same permutation as on the real unitary torus. -/
theorem signatureNormalizerPermutation_conj (g : N) (a : Fin n → ℂˣ) :
    (g.val : Mˣ) * D a * (g.val : Mˣ)⁻¹ =
      D (fun i => a ((signatureNormalizerPermutation n r g)⁻¹ i)) := by
  let w := signatureNormalizerPermutation n r g
  have h : (g.val : Mˣ) * D a = D (fun i => a (w⁻¹ i)) * (g.val : Mˣ) := by
    apply Units.ext
    ext i j
    change (((g.val : Mˣ) : M) * (D a : M)) i j =
      ((D (fun i => a (w⁻¹ i)) : M) * ((g.val : Mˣ) : M)) i j
    rw [blockScalar_val, blockScalar_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hz : ((g.val : Mˣ) : M) i j = 0
    · rw [hz, zero_mul, mul_zero]
    · have he : i = w j := (signatureNormalizerPermutation_support g i j).mp hz
      subst i
      simp [mul_comm]
  rw [h, mul_inv_cancel_right]

private theorem MonomialSupport.signature {g : U} {w : Equiv.Perm (Fin n)}
    (h : MonomialSupport (g : Mˣ) w) (j : Fin n) :
    (w j).val < r ↔ j.val < r := by
  have hU : ((g : Mˣ) : M) * signatureAdjoint n r (g : Mˣ) = algebraMap ℝ M 1 := by
    simpa using ((signatureAdjoint n r).mem_unitary_iff (g : Mˣ)).mp g.property
  have hJ := conjTranspose_mul_signature_mul_of_similitude hU one_ne_zero
  have hj := congrArg (fun A : M => A j j) hJ
  change (((g : Mˣ) : M)ᴴ * J * ((g : Mˣ) : M)) j j = _ at hj
  rw [Matrix.mul_apply, Finset.sum_eq_single (w j)] at hj
  · let z := ((g : Mˣ) : M) (w j) j
    have hentry : conj z * J (w j) (w j) * z = J j j := by
      simpa only [z, signatureMatrix, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_eq, Complex.ofReal_one, one_smul, starRingEnd_apply] using hj
    rw [mul_right_comm, ← Complex.normSq_eq_conj_mul_self] at hentry
    have hreal := congrArg Complex.re hentry
    by_cases hw : (w j).val < r <;> by_cases hj' : j.val < r <;>
      simp [signatureMatrix, hw, hj'] at hreal ⊢ <;> linarith [Complex.normSq_nonneg z]
  · intro i _ hi
    rw [not_ne_iff.mp (mt (h i j).mp hi), mul_zero]
  · simp

theorem signatureNormalizerPermutation_preserves (g : N) (j : Fin n) :
    (signatureNormalizerPermutation n r g j).val < r ↔ j.val < r :=
  (exists_monomialSupport g).choose_spec.signature j

private theorem permutation_mem_signatureUnitary (w : Equiv.Perm (Fin n))
    (hw : ∀ j, (w j).val < r ↔ j.val < r) :
    P w ∈ U := by
  have hstar : ((P w : Mˣ) : M)ᴴ = (((P w : Mˣ)⁻¹ : Mˣ) : M) := by
    rw [permutation_inv]
    ext i j
    have he : w.symm j = i ↔ w i = j := w.symm_apply_eq.trans eq_comm
    simp only [Matrix.conjTranspose_apply, permutation_entry, Equiv.Perm.inv_def, he]
    split <;> simp
  have hconj : (P w * signatureUnit n r * (P w)⁻¹ : Mˣ) = signatureUnit n r := by
    apply Units.ext
    ext i j
    rw [permutation_conjugate_entry]
    change J (w.symm i) (w.symm j) = J i j
    have hw' : (w.symm i).val < r ↔ i.val < r := by simpa using (hw (w.symm i)).symm
    simp only [signatureMatrix, Matrix.diagonal_apply, w.symm.injective.eq_iff, hw']
  rw [signatureUnitary, AlgebraInvolution.mem_unitary_iff, signatureAdjoint_eq, hstar]
  change (P w * (signatureUnit n r * (P w)⁻¹ * signatureUnit n r) : Mˣ).val = (1 : M)
  have hs : signatureUnit n r * signatureUnit n r = 1 :=
    Units.ext (signatureMatrix_sq n r)
  exact congrArg Units.val (calc
    P w * (signatureUnit n r * (P w)⁻¹ * signatureUnit n r) =
        (P w * signatureUnit n r * (P w)⁻¹) * signatureUnit n r := by group
    _ = 1 := by rw [hconj, hs])

private theorem permutation_mem_signatureNormalizer (w : Equiv.Perm (Fin n))
    (hw : ∀ j, (w j).val < r ↔ j.val < r) :
    (⟨P w, permutation_mem_signatureUnitary w hw⟩ : U) ∈ N := by
  rw [Subgroup.mem_normalizer_iff]
  intro t
  change (∃ a : Fin n → ℂˣ, D a = (t : Mˣ)) ↔
    ∃ a : Fin n → ℂˣ, D a = P w * (t : Mˣ) * (P w)⁻¹
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i => a (w⁻¹ i), by rw [← ha, permutation_conj_singletons_blockScalar]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (w i), ?_⟩
    calc
      D (fun i => a (w i)) = (P w)⁻¹ * D a * P w := by
        simpa only [permutation_inv, inv_inv] using
          (permutation_conj_singletons_blockScalar ℂ w⁻¹ a).symm
      _ = (t : Mˣ) := by rw [ha]; group

/-- The real Weyl action has exactly the permutations that preserve the signature blocks. -/
theorem mem_signatureNormalizerPermutation_range_iff (w : Equiv.Perm (Fin n)) :
    w ∈ (signatureNormalizerPermutation n r).range ↔ ∀ j, (w j).val < r ↔ j.val < r := by
  change (∃ g, signatureNormalizerPermutation n r g = w) ↔
    ∀ j, (w j).val < r ↔ j.val < r
  constructor
  · rintro ⟨g, rfl⟩
    exact signatureNormalizerPermutation_preserves g
  · intro hw
    let g : N :=
      ⟨⟨P w, permutation_mem_signatureUnitary w hw⟩, permutation_mem_signatureNormalizer w hw⟩
    refine ⟨g, ((exists_monomialSupport g).choose_spec).unique (fun i j => ?_)⟩
    change ((P w : Mˣ) : M) i j ≠ 0 ↔ _
    rw [permutation_entry]
    by_cases hij : i = w j <;> simp [hij, eq_comm]

/-- The kernel of the coordinate-line action is the diagonal torus in its normalizer. -/
theorem signatureNormalizerPermutation_ker :
    (signatureNormalizerPermutation n r).ker = (signatureDiagonalTorus n r).subgroupOf N := by
  ext g
  let w := signatureNormalizerPermutation n r g
  change w = 1 ↔ ∃ a : Fin n → ℂˣ, D a = (g.val : Mˣ)
  constructor
  · intro hw
    have h := signatureNormalizerPermutation_support g
    change ∀ i j, _ ↔ i = w j at h
    rw [hw] at h
    refine ⟨fun i => Units.mk0 _ ((h i i).mpr rfl), ?_⟩
    apply Units.ext
    ext i j
    by_cases hij : i = j
    · subst j
      rw [singletons_blockScalar_apply, ite_eq_left rfl, Units.val_mk0]
    · rw [singletons_blockScalar_apply, ite_eq_right hij, not_ne_iff.mp (mt (h i j).mp hij)]
  · rintro ⟨a, ha⟩
    refine ((exists_monomialSupport g).choose_spec).unique (fun i j => ?_)
    change (g.val : Mˣ).val i j ≠ 0 ↔ i = j
    rw [← ha, singletons_blockScalar_apply]
    by_cases hij : i = j <;> simp [hij]

/-- The normalizer modulo the diagonal torus is the group of signature-preserving
permutations acting on the coordinate lines. -/
def signatureDiagonalWeylEquiv :
    (N ⧸ (signatureDiagonalTorus n r).subgroupOf N) ≃*
      (signatureNormalizerPermutation n r).range :=
  (QuotientGroup.quotientMulEquivOfEq signatureNormalizerPermutation_ker.symm).trans
    (QuotientGroup.quotientKerEquivRange (signatureNormalizerPermutation n r))

end Langlands.Shimura
