import Langlands.Global.Factors.RealTwoBlockJacquetLeviIntegral
import Langlands.Global.RankinSelberg.RealGodementStepFubini

/-! # Block coordinates of the upper unipotent group of `GL_(r+t+2)(ℝ)` -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles OpenCell

private local instance (d : ℕ) : MeasurableSpace (GeneralLinear.upperUnipotent d ℝ) := borel _
private local instance (d : ℕ) : BorelSpace (GeneralLinear.upperUnipotent d ℝ) := ⟨rfl⟩

variable {r t : ℕ}

/-- Positions of the exchanged block structure `(t + 1, r + 1)`. -/
local notation "e" => swapBlockEquiv r t

/-! ## The index equivalence -/

/-- The strictly upper positions: those of the first exchanged block, those of the second, and the
rectangle between them. -/
def blockPairMap :
    (UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1)) ⊕ (Fin (t + 1) × Fin (r + 1)) →
      UpperEntryPair (r + t + 2)
  | .inl (.inl q) => ⟨(e (.inl q.val.1), e (.inl q.val.2)), by
      change ((e (.inl q.val.1) : Fin (r + t + 2)) : ℕ) < e (.inl q.val.2)
      rw [swapBlockEquiv_inl_val, swapBlockEquiv_inl_val]
      exact q.property⟩
  | .inl (.inr q) => ⟨(e (.inr q.val.1), e (.inr q.val.2)), by
      change ((e (.inr q.val.1) : Fin (r + t + 2)) : ℕ) < e (.inr q.val.2)
      rw [swapBlockEquiv_inr_val, swapBlockEquiv_inr_val]
      have := q.property
      change (q.val.1 : ℕ) < q.val.2 at this
      omega⟩
  | .inr ij => ⟨(e (.inl ij.1), e (.inr ij.2)), by
      change ((e (.inl ij.1) : Fin (r + t + 2)) : ℕ) < e (.inr ij.2)
      rw [swapBlockEquiv_inl_val, swapBlockEquiv_inr_val]
      have := ij.1.isLt
      omega⟩

theorem upperPair_lt {d : ℕ} (q : UpperEntryPair d) :
    ((q.val.1 : Fin d) : ℕ) < (q.val.2 : Fin d) ∧ ((q.val.2 : Fin d) : ℕ) < d :=
  ⟨q.property, q.val.2.isLt⟩

theorem blockPairMap_bijective : Function.Bijective (blockPairMap (r := r) (t := t)) := by
  constructor
  · intro x y hxy
    have h1 := congrArg (fun q : UpperEntryPair (r + t + 2) => ((q.val.1 : Fin (r + t + 2)) : ℕ)) hxy
    have h2 := congrArg (fun q : UpperEntryPair (r + t + 2) => ((q.val.2 : Fin (r + t + 2)) : ℕ)) hxy
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      simp only [blockPairMap, swapBlockEquiv_inl_val, swapBlockEquiv_inr_val] at h1 h2
    · congr 2; exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · have := upperPair_lt x; omega
    · have := upperPair_lt x; omega
    · have := upperPair_lt y; omega
    · congr 2; exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · have := y.1.isLt; omega
    · have := upperPair_lt y; omega
    · have := x.1.isLt; omega
    · congr 1; exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  · intro q
    obtain ⟨⟨p, p'⟩, hpp'⟩ := q
    have hpp : (p : ℕ) < p' := hpp'
    have hp' : (p' : ℕ) < r + t + 2 := p'.isLt
    by_cases h1 : (p' : ℕ) < t + 1
    · refine ⟨.inl (.inl ⟨(⟨p, by simp only [BlockShape.singletons_length]; omega⟩,
        ⟨p', by simp only [BlockShape.singletons_length]; omega⟩), by change (p : ℕ) < p'; exact hpp⟩), ?_⟩
      apply Subtype.ext
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · by_cases h2 : (p : ℕ) < t + 1
      · refine ⟨.inr (⟨p, h2⟩, ⟨p' - (t + 1), by omega⟩), ?_⟩
        apply Subtype.ext
        refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
        change t + 1 + ((p' : ℕ) - (t + 1)) = p'
        omega
      · refine ⟨.inl (.inr ⟨(⟨p - (t + 1), by simp only [BlockShape.singletons_length]; omega⟩,
            ⟨p' - (t + 1), by simp only [BlockShape.singletons_length]; omega⟩), by
              change (p : ℕ) - (t + 1) < (p' : ℕ) - (t + 1); omega⟩), ?_⟩
        apply Subtype.ext
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · change t + 1 + ((p : ℕ) - (t + 1)) = p
          omega
        · change t + 1 + ((p' : ℕ) - (t + 1)) = p'
          omega

/-- The index equivalence of the block coordinates. -/
def blockPairEquiv :
    (UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1)) ⊕ (Fin (t + 1) × Fin (r + 1)) ≃
      UpperEntryPair (r + t + 2) :=
  Equiv.ofBijective _ blockPairMap_bijective

/-! ## The chart -/

/-- Join two upper unipotent blocks and a rectangle into an upper unipotent matrix. -/
def blockChart :
    ((GeneralLinear.upperUnipotent (t + 1) ℝ × GeneralLinear.upperUnipotent (r + 1) ℝ) ×
        (Fin (t + 1) × Fin (r + 1) → ℝ)) ≃ᵐ GeneralLinear.upperUnipotent (r + t + 2) ℝ :=
  ((((upperEntryCoordinates (t + 1)).toMeasurableEquiv.prodCongr
        (upperEntryCoordinates (r + 1)).toMeasurableEquiv).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1) => ℝ)).symm).prodCongr
      (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1)) ⊕ (Fin (t + 1) × Fin (r + 1)) => ℝ)).symm.trans
      ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) blockPairEquiv).trans
        (upperEntryCoordinates (r + t + 2)).symm.toMeasurableEquiv))

/-- The chart transports the product of the entry measures to the upper entry measure. -/
theorem measurePreserving_blockChart (a : ℝˣ) :
    MeasurePreserving (blockChart (r := r) (t := t))
      (((upperStepHaar t a).prod (upperStepHaar r a)).prod
        (Measure.pi fun _ : Fin (t + 1) × Fin (r + 1) => (ArchimedeanLocal.realSelfDualMeasure a).measure))
      (upperStepHaar (r + t + 1) a) := by
  let ρ := (ArchimedeanLocal.realSelfDualMeasure a).measure
  let e₂ := (upperEntryCoordinates (t + 1) (K := ℝ)).toMeasurableEquiv
  let e₁ := (upperEntryCoordinates (r + 1) (K := ℝ)).toMeasurableEquiv
  let e' := (upperEntryCoordinates (r + t + 2) (K := ℝ)).toMeasurableEquiv
  have := upperStepHaar_sigmaFinite t a
  have := upperStepHaar_sigmaFinite r a
  have hU₂ : MeasurePreserving e₂.symm (upperEntryProductMeasure (ArchimedeanLocal.realSelfDualMeasure a) (t + 1))
      (upperStepHaar t a) := ⟨e₂.symm.measurable, rfl⟩
  have hU₁ : MeasurePreserving e₁.symm (upperEntryProductMeasure (ArchimedeanLocal.realSelfDualMeasure a) (r + 1))
      (upperStepHaar r a) := ⟨e₁.symm.measurable, rfl⟩
  have hU' : MeasurePreserving e'.symm
      (upperEntryProductMeasure (ArchimedeanLocal.realSelfDualMeasure a) (r + t + 2))
      (upperStepHaar (r + t + 1) a) := ⟨e'.symm.measurable, rfl⟩
  have hfirst : MeasurePreserving
      ((e₂.prodCongr e₁).trans (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1) => ℝ)).symm)
      ((upperStepHaar t a).prod (upperStepHaar r a)) (Measure.pi fun _ => ρ) :=
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1) => ρ)).comp
      ((hU₂.symm e₂.symm).prod (hU₁.symm e₁.symm))
  exact hU'.comp ((measurePreserving_piCongrLeft (fun _ : UpperEntryPair (r + t + 2) => ρ)
    blockPairEquiv).comp
    ((measurePreserving_sumPiEquivProdPi_symm
      (fun _ : (UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1)) ⊕ (Fin (t + 1) × Fin (r + 1)) => ρ)).comp
      (hfirst.prod (MeasurePreserving.id _))))


/-! ## Entries of the chart -/

theorem blockChart_entry (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ)
    (u₁ : GeneralLinear.upperUnipotent (r + 1) ℝ) (Y : Fin (t + 1) × Fin (r + 1) → ℝ)
    (x : (UpperEntryPair (t + 1) ⊕ UpperEntryPair (r + 1)) ⊕ (Fin (t + 1) × Fin (r + 1))) :
    (blockChart ((u₂, u₁), Y)).val.val (blockPairMap x).val.1 (blockPairMap x).val.2 =
      Sum.elim (Sum.elim (upperEntryCoordinates (t + 1) u₂) (upperEntryCoordinates (r + 1) u₁)) Y x := by
  change ((upperEntryCoordinates (r + t + 2) (K := ℝ)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) blockPairEquiv
      (Sum.elim (Sum.elim (upperEntryCoordinates (t + 1) u₂) (upperEntryCoordinates (r + 1) u₁)) Y))).val.val
      (blockPairEquiv x).val.1 (blockPairEquiv x).val.2 = _
  rw [upperEntryCoordinates_symm_upper _ (blockPairEquiv x).property]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) blockPairEquiv _ x

/-- The chart is the block matrix `[[u₂, Y], [0, u₁]]` in the exchanged coordinates. -/
theorem blockChart_submatrix (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ)
    (u₁ : GeneralLinear.upperUnipotent (r + 1) ℝ) (Y : Fin (t + 1) × Fin (r + 1) → ℝ) :
    ((blockChart ((u₂, u₁), Y)).val.val).submatrix e e =
      Matrix.fromBlocks (u₂.val.val) (Matrix.of fun i j => Y (i, j)) 0 (u₁.val.val) := by
  ext P Q
  rcases P with a | a <;> rcases Q with b | b
  · rcases lt_trichotomy a b with hab | rfl | hab
    · exact (blockChart_entry u₂ u₁ Y (.inl (.inl ⟨(a, b), hab⟩))).trans
        (upperEntryCoordinates_apply u₂ _)
    · simp [UpperUnipotent.entry_diag]
    · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, UpperUnipotent.entry_eq_zero _ hab,
        UpperUnipotent.entry_eq_zero _ (show e (.inl b) < e (.inl a) by
          change ((e (.inl b) : Fin (r + t + 2)) : ℕ) < e (.inl a)
          simp only [swapBlockEquiv_inl_val]
          exact hab)]
  · exact blockChart_entry u₂ u₁ Y (.inr (a, b))
  · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      UpperUnipotent.entry_eq_zero _ (show e (.inl b) < e (.inr a) by
        change ((e (.inl b) : Fin (r + t + 2)) : ℕ) < e (.inr a)
        simp only [swapBlockEquiv_inl_val, swapBlockEquiv_inr_val]
        have := b.isLt
        omega)]
  · rcases lt_trichotomy a b with hab | rfl | hab
    · exact (blockChart_entry u₂ u₁ Y (.inl (.inr ⟨(a, b), hab⟩))).trans
        (upperEntryCoordinates_apply u₁ _)
    · simp [UpperUnipotent.entry_diag]
    · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, UpperUnipotent.entry_eq_zero _ hab,
        UpperUnipotent.entry_eq_zero _ (show e (.inr b) < e (.inr a) by
          change ((e (.inr b) : Fin (r + t + 2)) : ℕ) < e (.inr a)
          simp only [swapBlockEquiv_inr_val]
          have : (b : ℕ) < a := hab
          omega)]


/-! ## The chart and the open cell -/

theorem weylLong_submatrix :
    ((weylLong (r + t + 2) ℝ : Langlands.GeneralLinear (r + t + 2) ℝ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ).submatrix (blockEquiv r t) e =
      Matrix.fromBlocks 0 ((weylLong (r + 1) ℝ : Langlands.GeneralLinear (r + 1) ℝ) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
        ((weylLong (t + 1) ℝ : Langlands.GeneralLinear (t + 1) ℝ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) 0 := by
  ext P Q
  rcases P with a | a <;> rcases Q with b | b <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, weylLong_entry,
      Fin.ext_iff, Fin.val_rev, blockEquiv_inl_val, blockEquiv_inr_val, swapBlockEquiv_inl_val,
      swapBlockEquiv_inr_val]
  all_goals have := a.isLt
  all_goals have := b.isLt
  all_goals split_ifs <;> first | rfl | (exfalso; omega)

theorem weylLong_eq_leviEmbedding_mul :
    weylLong (r + t + 2) ℝ = (blockShape r t).leviEmbedding ℝ
      (leviPair (weylLong (r + 1) ℝ) (weylLong (t + 1) ℝ)) * openCellWeyl ℝ r t := by
  apply Units.ext
  apply eq_of_submatrix_eq (blockEquiv r t) e
  rw [weylLong_submatrix, Units.val_mul,
    Matrix.submatrix_mul _ _ _ (blockEquiv r t) _ (blockEquiv r t).bijective,
    leviEmbedding_submatrix, openCellWeyl_submatrix, Matrix.fromBlocks_multiply]
  simp

/-- The rectangle coordinates `u₂ X` of the block chart. -/
def chartRectangle (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ) (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    Fin (t + 1) × Fin (r + 1) → ℝ :=
  fun ij => ((u₂.val.val * Matrix.of fun i j => X (i, j)) ij.1 ij.2)

theorem openCellWeyl_mul_blockChart (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ)
    (u₁ : GeneralLinear.upperUnipotent (r + 1) ℝ) (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    openCellWeyl ℝ r t * (blockChart ((u₂, u₁), chartRectangle u₂ X)).val =
      (blockShape r t).leviEmbedding ℝ (leviPair u₁.val u₂.val) *
        (openCellWeyl ℝ r t * openCellUnipotent ℝ r t (Matrix.of fun i j => X (i, j))) := by
  apply Units.ext
  apply eq_of_submatrix_eq (blockEquiv r t) e
  rw [Units.val_mul, Matrix.submatrix_mul _ _ _ (swapBlockEquiv r t) _ (swapBlockEquiv r t).bijective,
    openCellWeyl_submatrix,
    blockChart_submatrix, Units.val_mul,
    Matrix.submatrix_mul _ _ _ (blockEquiv r t) _ (blockEquiv r t).bijective,
    leviEmbedding_submatrix, openCell_submatrix]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero,
    Matrix.mul_one, zero_add, add_zero, levi₁, levi₂, leviPair_zero, leviPair_one]
  rfl

/-- The long Weyl element times the chart is the Levi Weyl element times the open cell point. -/
theorem weylLong_mul_blockChart (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ)
    (u₁ : GeneralLinear.upperUnipotent (r + 1) ℝ) (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    weylLong (r + t + 2) ℝ * (blockChart ((u₂, u₁), chartRectangle u₂ X)).val =
      (blockShape r t).leviEmbedding ℝ
          (leviPair (weylLong (r + 1) ℝ * u₁.val) (weylLong (t + 1) ℝ * u₂.val)) *
        (openCellWeyl ℝ r t * openCellUnipotent ℝ r t (Matrix.of fun i j => X (i, j))) := by
  rw [weylLong_eq_leviEmbedding_mul, mul_assoc, openCellWeyl_mul_blockChart, ← mul_assoc, ← map_mul,
    ← leviPair_mul]


/-! ## The standard character on the chart -/

theorem superdiagonal_sum_blocks (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) :
    ∑ i : Fin (r + t + 1), g i.castSucc i.succ =
      ∑ j : Fin t, g (e (.inl j.castSucc)) (e (.inl j.succ)) + g (e (.inl (Fin.last t))) (e (.inr 0)) +
        ∑ j : Fin r, g (e (.inr j.castSucc)) (e (.inr j.succ)) := by
  have h : t + (r + 1) = r + t + 1 := by omega
  have h1 : ∑ i : Fin t, g ((finCongr h) (Fin.castAdd (r + 1) i)).castSucc
      ((finCongr h) (Fin.castAdd (r + 1) i)).succ =
      ∑ j : Fin t, g (e (.inl j.castSucc)) (e (.inl j.succ)) := by
    exact Finset.sum_congr rfl fun j _ => rfl
  have h2 : g ((finCongr h) (Fin.natAdd t (0 : Fin (r + 1)))).castSucc
      ((finCongr h) (Fin.natAdd t (0 : Fin (r + 1)))).succ =
      g (e (.inl (Fin.last t))) (e (.inr 0)) := rfl
  have h3 : ∑ i : Fin r, g ((finCongr h) (Fin.natAdd t i.succ)).castSucc
      ((finCongr h) (Fin.natAdd t i.succ)).succ =
      ∑ j : Fin r, g (e (.inr j.castSucc)) (e (.inr j.succ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1 <;> apply Fin.ext <;> simp [swapBlockEquiv_inr_val] <;> omega
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add, Fin.sum_univ_succ]
  linarith [h1, h2, h3]

theorem standardCharacter_blockChart (b : ℝˣ) (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ)
    (u₁ : GeneralLinear.upperUnipotent (r + 1) ℝ) (Y : Fin (t + 1) × Fin (r + 1) → ℝ) :
    (Whittaker.standardCharacter (realScaledCharacter b) (r + t + 1) (blockChart ((u₂, u₁), Y)) : ℂ) =
      (Whittaker.standardCharacter (realScaledCharacter b) t u₂ : ℂ) *
        (Whittaker.standardCharacter (realScaledCharacter b) r u₁ : ℂ) *
          (realScaledCharacter b).complex (Y (Fin.last t, 0)) := by
  have hB := blockChart_submatrix u₂ u₁ Y
  have hent : ∀ P Q, (blockChart ((u₂, u₁), Y)).val.val (e P) (e Q) =
      Matrix.fromBlocks (u₂.val.val) (Matrix.of fun i j => Y (i, j)) 0 (u₁.val.val) P Q :=
    fun P Q => congrFun (congrFun hB P) Q
  simp only [Whittaker.standardCharacter_apply]
  rw [superdiagonal_sum_blocks]
  simp only [hent, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply]
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

/-! ## The shear and the Fubini formula -/

/-- The self-dual product measure on the rectangle coordinates. -/
abbrev rectMeasure (r t : ℕ) (a : ℝˣ) : Measure (Fin (t + 1) × Fin (r + 1) → ℝ) :=
  Measure.pi fun _ => (ArchimedeanLocal.realSelfDualMeasure a).measure

theorem chartRectangle_eq_toLin' (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ) :
    chartRectangle (r := r) u₂ = Matrix.toLin'
      (Matrix.kroneckerMap (· * ·) u₂.val.val (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) := by
  funext X ij
  obtain ⟨i, j⟩ := ij
  simp only [chartRectangle, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem det_chartRectangle (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ) :
    LinearMap.det (Matrix.toLin'
      (Matrix.kroneckerMap (· * ·) u₂.val.val (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ))) = 1 := by
  rw [LinearMap.det_toLin']
  rw [Matrix.det_kronecker, Langlands.RankinSelberg.unipotent_det, Matrix.det_one, one_pow, one_pow,
    one_mul]

/-- Left multiplication of the rectangle by an upper unipotent block preserves its measure. -/
theorem measurePreserving_chartRectangle (a : ℝˣ) (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ) :
    MeasurePreserving (chartRectangle (r := r) u₂) (rectMeasure r t a) (rectMeasure r t a) := by
  rw [chartRectangle_eq_toLin']
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := rectMeasure r t a)
    (f := Matrix.toLin'
      (Matrix.kroneckerMap (· * ·) u₂.val.val (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)))
    (by rw [det_chartRectangle]; exact one_ne_zero)
  rw [det_chartRectangle, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  exact h

theorem continuous_upperUnipotent_entry {d : ℕ} (i j : Fin d) :
    Continuous fun u : GeneralLinear.upperUnipotent d ℝ => u.val.val i j :=
  (continuous_apply_apply i j).comp (Units.continuous_val.comp continuous_subtype_val :
    Continuous fun u : GeneralLinear.upperUnipotent d ℝ =>
      ((u : Langlands.GeneralLinear d ℝ) : Matrix (Fin d) (Fin d) ℝ))

theorem measurable_chartRectangle :
    Measurable (Function.uncurry fun (q : GeneralLinear.upperUnipotent (t + 1) ℝ ×
        GeneralLinear.upperUnipotent (r + 1) ℝ) (X : Fin (t + 1) × Fin (r + 1) → ℝ) =>
      chartRectangle q.1 X) := by
  refine measurable_pi_iff.mpr fun ij => ?_
  simp only [Function.uncurry, chartRectangle, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((continuous_upperUnipotent_entry ij.1 k).measurable.comp
    (measurable_fst.comp measurable_fst)).mul ((measurable_pi_apply (k, ij.2)).comp measurable_snd)

/-- The block chart composed with the shear `Y = u₂ X`. -/
def shearChart (p : (GeneralLinear.upperUnipotent (t + 1) ℝ × GeneralLinear.upperUnipotent (r + 1) ℝ) ×
    (Fin (t + 1) × Fin (r + 1) → ℝ)) : GeneralLinear.upperUnipotent (r + t + 2) ℝ :=
  blockChart (p.1, chartRectangle p.1.1 p.2)

theorem measurePreserving_shearChart (a : ℝˣ) :
    MeasurePreserving (shearChart (r := r) (t := t))
      (((upperStepHaar t a).prod (upperStepHaar r a)).prod (rectMeasure r t a))
      (upperStepHaar (r + t + 1) a) := by
  have := upperStepHaar_sigmaFinite t a
  have := upperStepHaar_sigmaFinite r a
  have hshear : MeasurePreserving
      (fun p : (GeneralLinear.upperUnipotent (t + 1) ℝ × GeneralLinear.upperUnipotent (r + 1) ℝ) ×
        (Fin (t + 1) × Fin (r + 1) → ℝ) => (p.1, chartRectangle p.1.1 p.2))
      (((upperStepHaar t a).prod (upperStepHaar r a)).prod (rectMeasure r t a))
      (((upperStepHaar t a).prod (upperStepHaar r a)).prod (rectMeasure r t a)) :=
    (MeasurePreserving.id _).skew_product measurable_chartRectangle
      (Filter.Eventually.of_forall fun q => (measurePreserving_chartRectangle a q.1).map_eq)
  exact (measurePreserving_blockChart a).comp hshear

/-- **Fubini over the block chart.** An integrable function on the upper unipotent group of
`GL_(r+t+2)(ℝ)` integrates as an iterated integral over the rectangle `X` outside and the two
diagonal unipotent blocks inside. -/
theorem integral_upperStepHaar_eq_shearChart (a : ℝˣ)
    {G : GeneralLinear.upperUnipotent (r + t + 2) ℝ → ℂ} (hG : Integrable G (upperStepHaar (r + t + 1) a)) :
    Integrable (G ∘ shearChart) (((upperStepHaar t a).prod (upperStepHaar r a)).prod (rectMeasure r t a)) ∧
      ∫ u, G u ∂(upperStepHaar (r + t + 1) a) =
        ∫ X, ∫ q, G (shearChart (q, X)) ∂((upperStepHaar t a).prod (upperStepHaar r a))
          ∂(rectMeasure r t a) := by
  have := upperStepHaar_sigmaFinite t a
  have := upperStepHaar_sigmaFinite r a
  have hΦ := measurePreserving_shearChart (r := r) (t := t) a
  have hint : Integrable (G ∘ shearChart)
      (((upperStepHaar t a).prod (upperStepHaar r a)).prod (rectMeasure r t a)) :=
    hΦ.integrable_comp_of_integrable hG
  refine ⟨hint, ?_⟩
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable
    (hΦ.map_eq ▸ hG.aestronglyMeasurable)]
  exact integral_prod_symm _ hint

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
