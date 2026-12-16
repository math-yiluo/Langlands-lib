import Langlands.Covering.KazhdanPatterson.KPArchRowExtension
import Langlands.Group.GL.UpperUnipotentEntryCoordinates

/-! # Product measure on the strictly upper entries -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix MeasureTheory GeneralLinear

variable {k n : ℕ}
local notation:max "Mat" r:max => Matrix (Fin r) (Fin r) ℂ
local notation:max "Coords" r:max => UpperEntryPair r → ℂ

/-- Upper triangular matrix with diagonal `a` and unscaled upper entries `z`. -/
def triangularMatrix (a : Fin k → ℂ) (z : Coords k) : Mat k :=
  .of fun i j => if h : i < j then z ⟨(i,j), h⟩ else if i = j then a i else 0

@[simp] theorem triangularMatrix_diag (a : Fin k → ℂ) (z : Coords k) (i : Fin k) :
    triangularMatrix a z i i = a i := by simp [triangularMatrix]

@[simp] theorem triangularMatrix_upper (a : Fin k → ℂ) (z : Coords k) {i j : Fin k}
    (h : i < j) : triangularMatrix a z i j = z ⟨(i,j), h⟩ := by simp [triangularMatrix, h]

@[simp] theorem triangularMatrix_lower (a : Fin k → ℂ) (z : Coords k) {i j : Fin k}
    (h : j < i) : triangularMatrix a z i j = 0 := by simp [triangularMatrix, h.not_gt, h.ne']

theorem continuous_triangularMatrix :
    Continuous (fun p : (Fin k → ℂ) × (Coords k) => triangularMatrix p.1 p.2) := by
  apply continuous_matrix
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [triangularMatrix_upper _ _ h]
    fun_prop
  · simp only [triangularMatrix_diag]
    fun_prop
  · simp only [triangularMatrix_lower _ _ h]
    fun_prop

private def rowIndex (k : ℕ) : UpperEntryPair k ⊕ Fin k → UpperEntryPair (k+1)
  | .inl ij => ⟨(ij.val.1.succ, ij.val.2.succ), Fin.succ_lt_succ_iff.mpr ij.property⟩
  | .inr j => ⟨(0, j.succ), Fin.succ_pos j⟩

private theorem rowIndex_bijective (k : ℕ) : Function.Bijective (rowIndex k) := by
  constructor
  · intro i j h
    cases i <;> cases j <;> simp [rowIndex, Subtype.ext_iff, Prod.ext_iff] at h ⊢
    · exact h
    · exact absurd h.1 (Fin.succ_ne_zero _).symm
    · exact h
  · rintro ⟨⟨i,j⟩, h⟩
    change i < j at h
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i h).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact ⟨.inr j, rfl⟩
      | succ i => exact ⟨.inl ⟨(i,j), Fin.succ_lt_succ_iff.mp h⟩, rfl⟩

private def mergeRow (k : ℕ) : ((Coords k) × (Fin k → ℂ)) ≃ᵐ (Coords (k+1)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperEntryPair k ⊕ Fin k => ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (Equiv.ofBijective _ (rowIndex_bijective k)))

private theorem measurePreserving_mergeRow (k : ℕ) :
    MeasurePreserving (mergeRow k) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℂ) (Equiv.ofBijective _ (rowIndex_bijective k))).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : UpperEntryPair k ⊕ Fin k => ℂ))

private theorem mergeRow_apply (z : Coords k) (v : Fin k → ℂ) (i : UpperEntryPair k ⊕ Fin k) :
    mergeRow k (z,v) (rowIndex k i) = Sum.elim z v i := by
  let e := Equiv.ofBijective _ (rowIndex_bijective k)
  let f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperEntryPair k ⊕ Fin k => ℂ)).symm (z,v)
  change (Equiv.piCongrLeft (fun _ => ℂ) e f) (e i) = _
  rw [Equiv.piCongrLeft_apply_apply]
  cases i <;> rfl

private theorem triangularMatrix_mergeRow (a : Fin (k+1) → ℂ) (z : Coords k) (v : Fin k → ℂ) :
    triangularMatrix a (mergeRow k (z,v)) = extendRow (a 0) v (triangularMatrix (Fin.tail a) z) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp
  · rename_i j
    rw [triangularMatrix_upper _ _ (Fin.succ_pos j), extendRow_zero_succ]
    exact mergeRow_apply z v (.inr j)
  · simp [Fin.succ_pos]
  · rename_i i j
    rw [extendRow_succ_succ]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [triangularMatrix_upper _ _ (Fin.succ_lt_succ_iff.mpr hij), triangularMatrix_upper _ _ hij]
      exact mergeRow_apply z v (.inl ⟨(i,j), hij⟩)
    · rw [triangularMatrix_diag, triangularMatrix_diag]; rfl
    · rw [triangularMatrix_lower _ _ (Fin.succ_lt_succ_iff.mpr hij), triangularMatrix_lower _ _ hij]

/-- Lebesgue integral over the actual matrix entries above the diagonal. -/
def triangularIntegral (a : Fin k → ℂ) (F : Mat k → ℂ) : ℂ :=
  ∫ z, F (triangularMatrix a z)

theorem triangularIntegral_eq_rowIntegral {a : Fin k → ℂ} {F : Mat k → ℂ}
    (hf : Integrable (fun z => F (triangularMatrix a z))) :
    triangularIntegral a F = rowIntegral a F := by
  induction k with
  | zero =>
    let : IsEmpty (UpperEntryPair 0) := ⟨fun ij => Fin.elim0 ij.val.1⟩
    rw [triangularIntegral, Measure.volume_pi_eq_dirac (0 : Coords 0), integral_dirac, rowIntegral]
    exact congrArg F (Subsingleton.elim _ _)
  | succ k ih =>
    let H := fun p : (Coords k) × (Fin k → ℂ) => F (extendRow (a 0) p.2 (triangularMatrix (Fin.tail a) p.1))
    have hm := measurePreserving_mergeRow k
    have he : (fun z => F (triangularMatrix a z)) ∘ mergeRow k = H := by
      funext p
      exact congrArg F (triangularMatrix_mergeRow a p.1 p.2)
    have hi := hm.integrable_comp_of_integrable hf
    rw [he] at hi
    change Integrable H (volume.prod volume) at hi
    have hr := hm.integral_comp' (fun z => F (triangularMatrix a z))
    change (∫ p, ((fun z => F (triangularMatrix a z)) ∘ mergeRow k) p) = triangularIntegral a F at hr
    rw [he] at hr
    rw [← hr, rowIntegral]
    exact (integral_prod H hi).trans (ih (a := Fin.tail a)
      (F := fun T => ∫ v, F (extendRow (a 0) v T)) hi.integral_prod_left)

/-- Transfer of product integrals for measurable tests matching on simple spectra. -/
theorem triangularIntegral_pow (hn : 0 < n) {a : Fin k → ℂ} (ha : ∀ i, a i ≠ 0)
    {F G : Mat k → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable (fun z => F (triangularMatrix a z)))
    (hiG : Integrable (fun z => G (triangularMatrix (a ^ n) z)))
    (hFG : ∀ T S : Mat k, ∀ x : Fin k → ℝ, StrictMono x → (∀ i, 0 < x i) →
      HasSingularSquares T x → HasSingularSquares S (x ^ n) →
      F T = triangularWeight n x • G S) :
    triangularIntegral a F = triangularIntegral (a ^ n) G := by
  rw [triangularIntegral_eq_rowIntegral hiF, triangularIntegral_eq_rowIntegral hiG]
  exact rowIntegral_pow hn ha hF hG hFG

theorem hasCompactSupport_triangularMatrix (a : Fin k → ℂ) {F : Mat k → ℂ}
    (hc : HasCompactSupport F) : HasCompactSupport (fun z => F (triangularMatrix a z)) := by
  let P := fun T : Mat k => fun ij : UpperEntryPair k => T ij.val.1 ij.val.2
  have hP : Continuous P := by unfold P; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image hP)
  intro z hz
  refine ⟨triangularMatrix a z, subset_tsupport F hz, ?_⟩
  funext ij
  exact triangularMatrix_upper a z ij.property

theorem integrable_triangularMatrix (a : Fin k → ℂ) {F : Mat k → ℂ}
    (hF : Continuous F) (hc : HasCompactSupport F) :
    Integrable (fun z => F (triangularMatrix a z)) := by
  have ht : Continuous (triangularMatrix a) :=
    continuous_triangularMatrix.comp (continuous_const.prodMk continuous_id)
  exact (hF.comp ht).integrable_of_hasCompactSupport (hasCompactSupport_triangularMatrix a hc)

/-- Compactly supported continuous matching tests have equal product integrals. -/
theorem triangularIntegral_pow_of_compact (hn : 0 < n) {a : Fin k → ℂ} (ha : ∀ i, a i ≠ 0)
    {F G : Mat k → ℂ} (hF : Continuous F) (hcF : HasCompactSupport F)
    (hG : Continuous G) (hcG : HasCompactSupport G)
    (hFG : ∀ T S : Mat k, ∀ x : Fin k → ℝ, StrictMono x → (∀ i, 0 < x i) →
      HasSingularSquares T x → HasSingularSquares S (x ^ n) →
      F T = triangularWeight n x • G S) :
    triangularIntegral a F = triangularIntegral (a ^ n) G :=
  triangularIntegral_pow hn ha hF.measurable hG.measurable
    (integrable_triangularMatrix _ hF hcF) (integrable_triangularMatrix _ hG hcG) hFG

end Langlands.KazhdanPatterson.KPArchRadial
