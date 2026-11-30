import Langlands.Global.RankinSelberg.ComplexJacquetUnipotentMeasure
import Langlands.Global.Factors.ArchimedeanTwoBlockOpenCell

/-! # The entry Haar measure of `N_N` in two-block coordinates

For `N = r + t + 2`, every upper unipotent `n ∈ N_N(ℂ)` is uniquely `[[A, Y], [0, D]]` in the
block coordinates `(t + 1, r + 1)`, with `A ∈ N_(t+1)(ℂ)`, `D ∈ N_(r+1)(ℂ)` and `Y` a
`(t + 1) × (r + 1)` matrix. The entry Haar measure of `N_N` is the product of the entry Haar
measures of the blocks and the product measure on the columns of `Y`. Substituting `Y = A X`,
which preserves the column measure, every integrable function on `N_N` integrates as
`∫_X ∫_(A,D) F(diag(A, D) u'(X))`. -/

noncomputable section

open MeasureTheory
open scoped Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockUnipotentMeasure

open GeneralLinear (UpperEntryPair upperEntryCoordinates upperEntryProductMeasure
  upperEntryCoordinates_apply upperEntryCoordinates_symm_upper)
open HarmonicAnalysis (AdditiveHaarMeasure rowMeasure)
open ComplexJacquetUnipotentMeasure (entryHaar entryHaar_sigmaFinite)
open Langlands.Archimedean.ComplexPartialJacquet (vecMulEquiv vecMulEquiv_apply map_vecMulEquiv)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell (swapBlockEquiv swapBlockEquiv_inl_val
  swapBlockEquiv_inr_val)

local notation "N" => GeneralLinear.upperUnipotent

local instance twoBlockUnipotentMeasurable (m : ℕ) : MeasurableSpace (N m ℂ) := borel _
local instance twoBlockUnipotentBorel (m : ℕ) : BorelSpace (N m ℂ) := ⟨rfl⟩

variable {r t : ℕ}

/-- `omega` after unfolding the number of singleton blocks. -/
local macro "ue_omega" : tactic =>
  `(tactic| (try simp only [GeneralLinear.BlockShape.singletons_length] at *) <;> omega)

/-! ### The index decomposition -/

theorem valLt {d : ℕ} (x : Fin (GeneralLinear.BlockShape.singletons d).length) : (x : ℕ) < d :=
  x.isLt

theorem upper_val_lt {d : ℕ} (ij : UpperEntryPair d) : (ij.1.1 : ℕ) < ij.1.2 := ij.2

/-- Split a strictly upper position of `N_N` into a position of the first block, of the second
block, or of the rectangular block, indexed there by (column, row). -/
def splitIndex (ij : UpperEntryPair (r + t + 2)) :
    UpperEntryPair (t + 1) ⊕ (UpperEntryPair (r + 1) ⊕ (Fin (r + 1) × Fin (t + 1))) :=
  if hq : (ij.1.2 : ℕ) < t + 1 then
    Sum.inl ⟨(⟨ij.1.1, by have := upper_val_lt ij; ue_omega⟩, ⟨ij.1.2, hq⟩),
      upper_val_lt ij⟩
  else if hp : (ij.1.1 : ℕ) < t + 1 then
    Sum.inr (Sum.inr (⟨ij.1.2 - (t + 1), by have := valLt ij.1.2; ue_omega⟩, ⟨ij.1.1, hp⟩))
  else
    Sum.inr (Sum.inl ⟨(⟨ij.1.1 - (t + 1), by have := valLt ij.1.1; ue_omega⟩,
      ⟨ij.1.2 - (t + 1), by have := valLt ij.1.2; ue_omega⟩), by
        have := upper_val_lt ij
        change (ij.1.1 : ℕ) - (t + 1) < (ij.1.2 : ℕ) - (t + 1)
        ue_omega⟩)

/-- The inverse of `splitIndex`. -/
def joinIndex :
    UpperEntryPair (t + 1) ⊕ (UpperEntryPair (r + 1) ⊕ (Fin (r + 1) × Fin (t + 1))) →
      UpperEntryPair (r + t + 2)
  | Sum.inl ij => ⟨(⟨ij.1.1, by have := valLt ij.1.1; ue_omega⟩, ⟨ij.1.2, by have := valLt ij.1.2; ue_omega⟩),
      upper_val_lt ij⟩
  | Sum.inr (Sum.inl ij) => ⟨(⟨t + 1 + ij.1.1, by have := valLt ij.1.1; ue_omega⟩,
      ⟨t + 1 + ij.1.2, by have := valLt ij.1.2; ue_omega⟩), by
        have := upper_val_lt ij
        change t + 1 + (ij.1.1 : ℕ) < t + 1 + (ij.1.2 : ℕ)
        ue_omega⟩
  | Sum.inr (Sum.inr ji) => ⟨(⟨ji.2, by have := ji.2.isLt; ue_omega⟩,
      ⟨t + 1 + ji.1, by have := ji.1.isLt; ue_omega⟩), by
        change (ji.2 : ℕ) < t + 1 + (ji.1 : ℕ)
        have := ji.2.isLt
        ue_omega⟩

theorem joinIndex_splitIndex (ij : UpperEntryPair (r + t + 2)) :
    joinIndex (splitIndex ij) = ij := by
  obtain ⟨⟨p, q⟩, hpq⟩ := ij
  have hpq' : (p : ℕ) < q := hpq
  unfold splitIndex
  split_ifs with hq hp
  · rfl
  · apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp [joinIndex]
    ue_omega
  · apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp [joinIndex] <;> ue_omega

theorem splitIndex_joinIndex
    (x : UpperEntryPair (t + 1) ⊕ (UpperEntryPair (r + 1) ⊕ (Fin (r + 1) × Fin (t + 1)))) :
    splitIndex (joinIndex x) = x := by
  rcases x with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩ | ⟨j, i⟩
  · have hj := j.isLt
    simp only [joinIndex, splitIndex, hj, dif_pos]
  · have hi := i.isLt
    have hj := j.isLt
    have h1 : ¬ (t + 1 + (j : ℕ) < t + 1) := by omega
    have h2 : ¬ (t + 1 + (i : ℕ) < t + 1) := by omega
    simp only [joinIndex, splitIndex, h1, h2, dif_neg, not_false_eq_true]
    congr 2
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  · have hi := i.isLt
    have h1 : ¬ (t + 1 + (j : ℕ) < t + 1) := by omega
    simp only [joinIndex, splitIndex, h1, hi, dif_neg, dif_pos, not_false_eq_true]
    congr 2
    exact Prod.ext (Fin.ext (by simp)) rfl

/-- The decomposition of the strictly upper positions of `N_N`. -/
def indexEquiv : UpperEntryPair (r + t + 2) ≃
    UpperEntryPair (t + 1) ⊕ (UpperEntryPair (r + 1) ⊕ (Fin (r + 1) × Fin (t + 1))) where
  toFun := splitIndex
  invFun := joinIndex
  left_inv := joinIndex_splitIndex
  right_inv := splitIndex_joinIndex

/-! ### Product measures -/

/-- The product measure on the columns of a `(t + 1) × (r + 1)` matrix. -/
def columnMeasure (μ : AdditiveHaarMeasure ℂ) (r t : ℕ) : Measure (Fin (r + 1) → Fin (t + 1) → ℂ) :=
  Measure.pi fun _ => rowMeasure μ (t + 1)

instance (μ : AdditiveHaarMeasure ℂ) : SigmaFinite (columnMeasure μ r t) := by
  unfold columnMeasure
  infer_instance

/-- Uncurrying a finite product measure of rows. -/
theorem measurePreserving_curry_symm (μ : AdditiveHaarMeasure ℂ) (a b : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) ℂ).symm
      (Measure.pi fun _ : Fin a => rowMeasure μ b)
      (Measure.pi fun _ : Fin a × Fin b => μ.measure) := by
  refine ⟨(MeasurableEquiv.curry (Fin a) (Fin b) ℂ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hpre : (MeasurableEquiv.curry (Fin a) (Fin b) ℂ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j => Set.univ.pi fun i => s (j, i) := by
    ext x
    simp [MeasurableEquiv.curry]
  rw [hpre, Measure.pi_pi]
  simp only [rowMeasure, Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Currying a finite product measure. -/
theorem measurePreserving_curry (μ : AdditiveHaarMeasure ℂ) (a b : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) ℂ)
      (Measure.pi fun _ : Fin a × Fin b => μ.measure)
      (Measure.pi fun _ : Fin a => rowMeasure μ b) :=
  (measurePreserving_curry_symm μ a b).symm _

/-! ### Block coordinates on `N_N` -/

variable (r t) in
/-- The block coordinates `(A, D, Y)` of `N_N`, with `Y` given by its columns. -/
def blockCoordinates : N (r + t + 2) ℂ ≃ᵐ
    N (t + 1) ℂ × (N (r + 1) ℂ × (Fin (r + 1) → Fin (t + 1) → ℂ)) :=
  (upperEntryCoordinates (K := ℂ) (r + t + 2)).toMeasurableEquiv.trans <|
    (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (indexEquiv (r := r) (t := t))).trans <|
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans <|
        ((upperEntryCoordinates (K := ℂ) (t + 1)).symm.toMeasurableEquiv.prodCongr
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
            ((upperEntryCoordinates (K := ℂ) (r + 1)).symm.toMeasurableEquiv.prodCongr
              (MeasurableEquiv.curry (Fin (r + 1)) (Fin (t + 1)) ℂ))))

/-- The entries of the element of `N_N` with block coordinates `(A, D, Y)`. -/
def blockEntries (A : N (t + 1) ℂ) (D : N (r + 1) ℂ) (Y : Fin (r + 1) → Fin (t + 1) → ℂ) :
    UpperEntryPair (r + t + 2) → ℂ := fun ij =>
  Sum.elim (upperEntryCoordinates (K := ℂ) (t + 1) A)
    (Sum.elim (upperEntryCoordinates (K := ℂ) (r + 1) D) (Function.uncurry Y))
    (indexEquiv (r := r) (t := t) ij)

theorem blockCoordinates_symm (A : N (t + 1) ℂ) (D : N (r + 1) ℂ)
    (Y : Fin (r + 1) → Fin (t + 1) → ℂ) :
    (blockCoordinates r t).symm (A, (D, Y)) =
      (upperEntryCoordinates (K := ℂ) (r + t + 2)).symm (blockEntries A D Y) := rfl

/-! ### Measure preservation -/

theorem measurePreserving_coordinates_symm (μ : AdditiveHaarMeasure ℂ) (m : ℕ) :
    MeasurePreserving (upperEntryCoordinates (K := ℂ) m).symm.toMeasurableEquiv
      (upperEntryProductMeasure μ m) (entryHaar μ m) :=
  ⟨(upperEntryCoordinates (K := ℂ) m).symm.measurable, rfl⟩

theorem measurePreserving_blockCoordinates (μ : AdditiveHaarMeasure ℂ) :
    MeasurePreserving (blockCoordinates r t) (entryHaar μ (r + t + 2))
      ((entryHaar μ (t + 1)).prod ((entryHaar μ (r + 1)).prod (columnMeasure μ r t))) := by
  have : SigmaFinite μ.measure := inferInstance
  have := entryHaar_sigmaFinite μ (t + 1)
  have := entryHaar_sigmaFinite μ (r + 1)
  have h₀ := (measurePreserving_coordinates_symm μ (r + t + 2)).symm _
  have h₁ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (indexEquiv (r := r) (t := t)))
      (upperEntryProductMeasure μ (r + t + 2)) (Measure.pi fun _ => μ.measure) :=
    measurePreserving_piCongrLeft (fun _ => μ.measure) indexEquiv
  have h₂ := measurePreserving_sumPiEquivProdPi (X := fun _ :
    UpperEntryPair (t + 1) ⊕ (UpperEntryPair (r + 1) ⊕ (Fin (r + 1) × Fin (t + 1))) => ℂ)
    (fun _ => μ.measure)
  have h₃ := measurePreserving_sumPiEquivProdPi (X := fun _ :
    UpperEntryPair (r + 1) ⊕ (Fin (r + 1) × Fin (t + 1)) => ℂ) (fun _ => μ.measure)
  have h₄ : MeasurePreserving
      ((upperEntryCoordinates (K := ℂ) (r + 1)).symm.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.curry (Fin (r + 1)) (Fin (t + 1)) ℂ))
      ((upperEntryProductMeasure μ (r + 1)).prod (Measure.pi fun _ : Fin (r + 1) × Fin (t + 1) =>
        μ.measure))
      ((entryHaar μ (r + 1)).prod (columnMeasure μ r t)) :=
    (measurePreserving_coordinates_symm μ (r + 1)).prod (measurePreserving_curry μ (r + 1) (t + 1))
  have h₅ : MeasurePreserving
      ((upperEntryCoordinates (K := ℂ) (t + 1)).symm.toMeasurableEquiv.prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
          ((upperEntryCoordinates (K := ℂ) (r + 1)).symm.toMeasurableEquiv.prodCongr
            (MeasurableEquiv.curry (Fin (r + 1)) (Fin (t + 1)) ℂ))))
      ((upperEntryProductMeasure μ (t + 1)).prod (Measure.pi fun _ :
        UpperEntryPair (r + 1) ⊕ (Fin (r + 1) × Fin (t + 1)) => μ.measure))
      ((entryHaar μ (t + 1)).prod ((entryHaar μ (r + 1)).prod (columnMeasure μ r t))) :=
    (measurePreserving_coordinates_symm μ (t + 1)).prod (h₃.trans h₄)
  exact h₀.trans (h₁.trans (h₂.trans h₅))

/-- Unipotent matrices preserve the product measure on columns. -/
theorem measurePreserving_unipotent_mulVec (μ : AdditiveHaarMeasure ℂ) {m : ℕ} (u : N m ℂ) :
    MeasurePreserving (u.val.val.mulVec) (rowMeasure μ m) (rowMeasure μ m) := by
  have : SigmaFinite μ.measure := inferInstance
  have hdet : u.val.val.transpose.det = 1 := by
    rw [Matrix.det_transpose, Langlands.Archimedean.ComplexMaximalParabolicIntegration.det_upperUnipotent]
  let e := vecMulEquiv (hdet ▸ one_ne_zero)
  have he : (e : (Fin m → ℂ) → (Fin m → ℂ)) = u.val.val.mulVec := by
    funext v
    rw [vecMulEquiv_apply, Matrix.vecMul_transpose]
  rw [← he]
  refine ⟨e.measurable, ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul (rowMeasure μ m) volume,
    Measure.map_smul _ e.measurable.aemeasurable, map_vecMulEquiv]
  simp [hdet]

variable (r t) in
/-- The substitution `Y = A X` on the columns. -/
def shearEquiv : N (t + 1) ℂ × (N (r + 1) ℂ × (Fin (r + 1) → Fin (t + 1) → ℂ)) ≃ᵐ
    N (t + 1) ℂ × (N (r + 1) ℂ × (Fin (r + 1) → Fin (t + 1) → ℂ)) where
  toFun p := (p.1, (p.2.1, fun j => p.1.val.val *ᵥ p.2.2 j))
  invFun p := (p.1, (p.2.1, fun j => (p.1⁻¹).val.val *ᵥ p.2.2 j))
  left_inv p := by
    ext j : 3
    · rfl
    · rfl
    · simp only [Matrix.mulVec_mulVec]
      rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one,
        Matrix.one_mulVec]
  right_inv p := by
    ext j : 3
    · rfl
    · rfl
    · simp only [Matrix.mulVec_mulVec]
      rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, Units.val_one,
        Matrix.one_mulVec]
  measurable_toFun := by
    refine measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun i => ?_))
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
    · exact ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i k).measurable.comp
        measurable_fst
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd.snd)
  measurable_invFun := by
    refine measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun i => ?_))
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
    · exact ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)).matrix_elem
        i k).measurable.comp measurable_fst
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd.snd)

theorem measurePreserving_shearEquiv (μ : AdditiveHaarMeasure ℂ) :
    MeasurePreserving (shearEquiv r t)
      ((entryHaar μ (t + 1)).prod ((entryHaar μ (r + 1)).prod (columnMeasure μ r t)))
      ((entryHaar μ (t + 1)).prod ((entryHaar μ (r + 1)).prod (columnMeasure μ r t))) := by
  have : SigmaFinite μ.measure := inferInstance
  have := entryHaar_sigmaFinite μ (t + 1)
  have := entryHaar_sigmaFinite μ (r + 1)
  refine (MeasurePreserving.id (entryHaar μ (t + 1))).skew_product
    (g := fun (A : N (t + 1) ℂ) (q : N (r + 1) ℂ × (Fin (r + 1) → Fin (t + 1) → ℂ)) =>
      (q.1, fun j => A.val.val *ᵥ q.2 j)) ?_ (ae_of_all _ fun A => ?_)
  · exact (shearEquiv r t).measurable.snd
  · exact ((MeasurePreserving.id (entryHaar μ (r + 1))).prod
      (measurePreserving_pi (fun _ => rowMeasure μ (t + 1)) (fun _ => rowMeasure μ (t + 1))
        fun _ => measurePreserving_unipotent_mulVec μ A)).map_eq

variable (r t) in
/-- The element `diag(A, D) u'(X)` of `N_N`, with `X` given by its columns. -/
def blockElement (A : N (t + 1) ℂ) (D : N (r + 1) ℂ) (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    N (r + t + 2) ℂ :=
  (blockCoordinates r t).symm (shearEquiv r t (A, (D, X)))

/-- **Fubini on `N_N`.** -/
theorem integral_eq_integral_blockElement (μ : AdditiveHaarMeasure ℂ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : N (r + t + 2) ℂ → E}
    (hF : Integrable F (entryHaar μ (r + t + 2))) :
    ∫ n, F n ∂(entryHaar μ (r + t + 2)) =
      ∫ X, ∫ p, F (blockElement r t p.1 p.2 X) ∂((entryHaar μ (t + 1)).prod (entryHaar μ (r + 1)))
        ∂(columnMeasure μ r t) := by
  have : SigmaFinite μ.measure := inferInstance
  have := entryHaar_sigmaFinite μ (t + 1)
  have := entryHaar_sigmaFinite μ (r + 1)
  let e : (Fin (r + 1) → Fin (t + 1) → ℂ) × (N (t + 1) ℂ × N (r + 1) ℂ) ≃ᵐ N (r + t + 2) ℂ :=
    (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc).trans
      ((shearEquiv r t).trans (blockCoordinates r t).symm)
  have he : MeasurePreserving e ((columnMeasure μ r t).prod
      ((entryHaar μ (t + 1)).prod (entryHaar μ (r + 1)))) (entryHaar μ (r + t + 2)) := by
    have h₁ : MeasurePreserving (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc)
        ((columnMeasure μ r t).prod ((entryHaar μ (t + 1)).prod (entryHaar μ (r + 1))))
        ((entryHaar μ (t + 1)).prod ((entryHaar μ (r + 1)).prod (columnMeasure μ r t))) :=
      (Measure.measurePreserving_swap).trans ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    exact h₁.trans ((measurePreserving_shearEquiv μ).trans
      ((measurePreserving_blockCoordinates μ).symm _))
  rw [← he.integral_comp' (g := F)]
  have hint : Integrable (fun z => F (e z)) ((columnMeasure μ r t).prod
      ((entryHaar μ (t + 1)).prod (entryHaar μ (r + 1)))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hF
  exact integral_prod _ hint

/-! ### The matrix of `diag(A, D) u'(X)` -/

/-- The `(t + 1) × (r + 1)` matrix with columns `X`. -/
def columnsMatrix (X : Fin (r + 1) → Fin (t + 1) → ℂ) : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i j => X j i

theorem blockElement_upper (A : N (t + 1) ℂ) (D : N (r + 1) ℂ) (X : Fin (r + 1) → Fin (t + 1) → ℂ)
    {p q : Fin (r + t + 2)} (h : p < q) :
    (blockElement r t A D X).val.val p q =
      blockEntries A D (fun j => A.val.val *ᵥ X j) ⟨(p, q), h⟩ :=
  upperEntryCoordinates_symm_upper _ h

theorem blockElement_val (A : N (t + 1) ℂ) (D : N (r + 1) ℂ) (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    ((blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ).submatrix (swapBlockEquiv r t)
          (swapBlockEquiv r t) =
      Matrix.fromBlocks A.val.val (A.val.val * columnsMatrix X) 0 D.val.val := by
  have hu := (blockElement r t A D X).2
  ext x y
  simp only [Matrix.submatrix_apply]
  rcases x with i | i <;> rcases y with j | j
  · rcases lt_trichotomy i j with hij | rfl | hij
    · have hlt : swapBlockEquiv r t (Sum.inl i) < swapBlockEquiv r t (Sum.inl j) := by
        rw [Fin.lt_def, swapBlockEquiv_inl_val, swapBlockEquiv_inl_val]; exact hij
      rw [blockElement_upper A D X hlt]
      have hq : ((swapBlockEquiv r t (Sum.inl j) : Fin (r + t + 2)) : ℕ) < t + 1 := by
        rw [swapBlockEquiv_inl_val]; exact j.isLt
      simp only [blockEntries, indexEquiv, Equiv.coe_fn_mk, splitIndex, dif_pos hq, Sum.elim_inl,
        upperEntryCoordinates_apply, Matrix.fromBlocks_apply₁₁]
      congr 1
    · rw [Matrix.fromBlocks_apply₁₁, hu.2, A.2.2]
    · have hlt : swapBlockEquiv r t (Sum.inl j) < swapBlockEquiv r t (Sum.inl i) := by
        rw [Fin.lt_def, swapBlockEquiv_inl_val, swapBlockEquiv_inl_val]; exact hij
      rw [Matrix.fromBlocks_apply₁₁, hu.1 hlt, A.2.1 hij]
  · have hlt : swapBlockEquiv r t (Sum.inl i) < swapBlockEquiv r t (Sum.inr j) := by
      rw [Fin.lt_def, swapBlockEquiv_inl_val, swapBlockEquiv_inr_val]; have := i.isLt; omega
    rw [blockElement_upper A D X hlt]
    have hq : ¬ ((swapBlockEquiv r t (Sum.inr j) : Fin (r + t + 2)) : ℕ) < t + 1 := by
      rw [swapBlockEquiv_inr_val]; omega
    have hp : ((swapBlockEquiv r t (Sum.inl i) : Fin (r + t + 2)) : ℕ) < t + 1 := by
      rw [swapBlockEquiv_inl_val]; exact i.isLt
    simp only [blockEntries, indexEquiv, Equiv.coe_fn_mk, splitIndex, dif_neg hq, dif_pos hp,
      Sum.elim_inr, Function.uncurry_apply_pair, Matrix.fromBlocks_apply₁₂, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, columnsMatrix, Matrix.of_apply]
    have hj : (⟨((swapBlockEquiv r t (Sum.inr j) : Fin (r + t + 2)) : ℕ) - (t + 1), by
        rw [swapBlockEquiv_inr_val]; omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp)
    have hi : (⟨((swapBlockEquiv r t (Sum.inl i) : Fin (r + t + 2)) : ℕ), hp⟩ : Fin (t + 1)) = i :=
      Fin.ext (by simp)
    rw [hj, hi]
  · have hlt : swapBlockEquiv r t (Sum.inl j) < swapBlockEquiv r t (Sum.inr i) := by
      rw [Fin.lt_def, swapBlockEquiv_inl_val, swapBlockEquiv_inr_val]; have := j.isLt; omega
    rw [Matrix.fromBlocks_apply₂₁, hu.1 hlt]
    rfl
  · rcases lt_trichotomy i j with hij | rfl | hij
    · have hlt : swapBlockEquiv r t (Sum.inr i) < swapBlockEquiv r t (Sum.inr j) := by
        rw [Fin.lt_def, swapBlockEquiv_inr_val, swapBlockEquiv_inr_val]
        have : (i : ℕ) < j := hij
        omega
      rw [blockElement_upper A D X hlt]
      have hq : ¬ ((swapBlockEquiv r t (Sum.inr j) : Fin (r + t + 2)) : ℕ) < t + 1 := by
        rw [swapBlockEquiv_inr_val]; omega
      have hp : ¬ ((swapBlockEquiv r t (Sum.inr i) : Fin (r + t + 2)) : ℕ) < t + 1 := by
        rw [swapBlockEquiv_inr_val]; omega
      simp only [blockEntries, indexEquiv, Equiv.coe_fn_mk, splitIndex, dif_neg hq, dif_neg hp,
        Sum.elim_inr, Sum.elim_inl, upperEntryCoordinates_apply, Matrix.fromBlocks_apply₂₂]
      exact congrArg₂ (fun a b => D.val.val a b) (Fin.ext (by simp)) (Fin.ext (by simp))
    · rw [Matrix.fromBlocks_apply₂₂, hu.2, D.2.2]
    · have hlt : swapBlockEquiv r t (Sum.inr j) < swapBlockEquiv r t (Sum.inr i) := by
        rw [Fin.lt_def, swapBlockEquiv_inr_val, swapBlockEquiv_inr_val]
        have : (j : ℕ) < i := hij
        omega
      rw [Matrix.fromBlocks_apply₂₂, hu.1 hlt, D.2.1 hij]

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockUnipotentMeasure
