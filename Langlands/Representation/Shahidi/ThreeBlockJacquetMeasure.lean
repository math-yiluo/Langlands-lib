import Langlands.Representation.Shahidi.OpenCellThreeBlockMeasure

/-! # The Jacquet change of variables for three blocks

For three blocks of arbitrary ranks, the column and row decompositions
and the matrix shear relate the two orders of the Jacquet integration.
The product measures in this calculation use a single scalar Haar
measure on the field. -/

noncomputable section

open MeasureTheory

namespace Langlands.Shahidi

open HarmonicAnalysis RankinSelberg

universe uF

variable {F : Type uF} [MeasurableSpace F] {a b c : ℕ}

/-- In the exchanged coordinates the first `i` entries and the following `j`
entries fill a space indexed by `Fin (j + i)`. -/
def swappedBlockIndex (i j : ℕ) : Fin i ⊕ Fin j ≃ Fin (j + i) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm i j))

@[simp] theorem swappedBlockIndex_inl_val (i j : ℕ) (k : Fin i) :
    (swappedBlockIndex i j (.inl k)).val = k.val := rfl

@[simp] theorem swappedBlockIndex_inr_val (i j : ℕ) (k : Fin j) :
    (swappedBlockIndex i j (.inr k)).val = i + k.val := rfl

/-- Split the columns in their exchanged order. -/
def swappedColumnSplit : Matrix (Fin c) (Fin (a + b)) F ≃ᵐ
    Matrix (Fin c) (Fin b) F × Matrix (Fin c) (Fin a) F :=
  (MeasurableEquiv.piCongrRight fun _ : Fin c =>
    (MeasurableEquiv.piCongrLeft (fun _ => F) (swappedBlockIndex b a)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin b ⊕ Fin a => F))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)

/-- Split the rows in their exchanged order. -/
def swappedRowSplit : Matrix (Fin (b + c)) (Fin a) F ≃ᵐ
    Matrix (Fin c) (Fin a) F × Matrix (Fin b) (Fin a) F :=
  (MeasurableEquiv.piCongrLeft (fun _ => Fin a → F) (swappedBlockIndex c b)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin c ⊕ Fin b => Fin a → F))

theorem swappedColumnSplit_apply (Y : Matrix (Fin c) (Fin (a + b)) F) :
    swappedColumnSplit Y =
      (fun i j => Y i (swappedBlockIndex b a (.inl j)),
        fun i j => Y i (swappedBlockIndex b a (.inr j))) := rfl

theorem swappedRowSplit_apply (Y : Matrix (Fin (b + c)) (Fin a) F) :
    swappedRowSplit Y =
      (fun i => Y (swappedBlockIndex c b (.inl i)), fun j => Y (swappedBlockIndex c b (.inr j))) :=
  rfl

section Splits

variable [AddGroup F] [TopologicalSpace F]
variable (ν : AdditiveHaarMeasure F) [SigmaFinite ν.measure]

theorem measurePreserving_swappedColumnSplit :
    MeasurePreserving (swappedColumnSplit (F := F) (a := a) (b := b) (c := c))
      (rectangularMeasure ν c (a + b))
      ((rectangularMeasure ν c b).prod (rectangularMeasure ν c a)) := by
  have hrow := (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin b ⊕ Fin a => ν.measure)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (a + b) => ν.measure)
      (swappedBlockIndex b a)).symm
  have hpi := measurePreserving_pi (fun _ : Fin c => Measure.pi fun _ => ν.measure)
    (fun _ : Fin c => (Measure.pi fun _ : Fin b => ν.measure).prod
      (Measure.pi fun _ : Fin a => ν.measure)) (fun _ => hrow)
  have harr := measurePreserving_arrowProdEquivProdArrow (Fin b → F)
    (Fin a → F) (Fin c) (fun _ => Measure.pi fun _ => ν.measure)
    (fun _ => Measure.pi fun _ => ν.measure)
  exact harr.comp hpi

theorem measurePreserving_swappedRowSplit :
    MeasurePreserving (swappedRowSplit (F := F) (a := a) (b := b) (c := c))
      (rectangularMeasure ν (b + c) a)
      ((rectangularMeasure ν c a).prod (rectangularMeasure ν b a)) :=
  (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin c ⊕ Fin b => Measure.pi fun _ : Fin a => ν.measure)).comp
    (measurePreserving_piCongrLeft
      (fun _ : Fin (b + c) => Measure.pi fun _ : Fin a => ν.measure)
      (swappedBlockIndex c b)).symm

end Splits

section Shear

variable [Ring F] [MeasurableAdd₂ F] [MeasurableMul₂ F]

private theorem measurable_rectangularMul {X : Type*} [MeasurableSpace X]
    {f : X → Matrix (Fin c) (Fin b) F} {g : X → Matrix (Fin b) (Fin a) F}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x * g x := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hf.eval_matrix).mul (hg.eval_matrix)

variable [MeasurableNeg F]

private def jacquetShear :
    (Matrix (Fin c) (Fin b) F × Matrix (Fin b) (Fin a) F) × Matrix (Fin c) (Fin a) F ≃ᵐ
    (Matrix (Fin c) (Fin b) F × Matrix (Fin b) (Fin a) F) × Matrix (Fin c) (Fin a) F where
  toFun x := (x.1, x.2 - x.1.1 * x.1.2)
  invFun x := (x.1, x.2 + x.1.1 * x.1.2)
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := by
    refine measurable_fst.prodMk (Measurable.of_eval_matrix _ fun _ _ => ?_)
    simp only [Matrix.sub_apply]
    exact (measurable_snd.eval_matrix).sub
      ((measurable_rectangularMul measurable_fst.fst measurable_fst.snd).eval_matrix)
  measurable_invFun := by
    refine measurable_fst.prodMk (Measurable.of_eval_matrix _ fun _ _ => ?_)
    simp only [Matrix.add_apply]
    exact (measurable_snd.eval_matrix).add
      ((measurable_rectangularMul measurable_fst.fst measurable_fst.snd).eval_matrix)

/-- In the two factorizations with ranks `(a,b,c)`, write the outer matrix of
the first as `[X | Y]`. Then the two matrices of the second factorization
are `X` and the stacked matrix with blocks `Y - X * Z` and `Z`. -/
def threeBlockJacquetChange :
    Matrix (Fin c) (Fin (a + b)) F × Matrix (Fin b) (Fin a) F ≃ᵐ
    Matrix (Fin c) (Fin b) F × Matrix (Fin (b + c)) (Fin a) F :=
  ((((swappedColumnSplit.prodCongr (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm)).trans jacquetShear).trans
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm))).trans
    ((MeasurableEquiv.refl _).prodCongr swappedRowSplit.symm)

theorem threeBlockJacquetChange_blocks (Y : Matrix (Fin c) (Fin (a + b)) F)
    (Z : Matrix (Fin b) (Fin a) F) :
    (threeBlockJacquetChange (Y, Z)).1 = (swappedColumnSplit Y).1 ∧
      swappedRowSplit (threeBlockJacquetChange (Y, Z)).2 =
        ((swappedColumnSplit Y).2 - (swappedColumnSplit Y).1 * Z, Z) := by
  refine ⟨rfl, ?_⟩
  change swappedRowSplit (swappedRowSplit.symm (_, _)) = _
  exact MeasurableEquiv.apply_symm_apply _ _

variable [TopologicalSpace F] (ν : AdditiveHaarMeasure F) [SigmaFinite ν.measure]

private theorem measurePreserving_jacquetShear :
    MeasurePreserving (jacquetShear (F := F) (a := a) (b := b) (c := c))
      (((rectangularMeasure ν c b).prod (rectangularMeasure ν b a)).prod
        (rectangularMeasure ν c a))
      (((rectangularMeasure ν c b).prod (rectangularMeasure ν b a)).prod
        (rectangularMeasure ν c a)) := by
  let : MeasurableAdd (Matrix (Fin c) (Fin a) F) :=
    inferInstanceAs (MeasurableAdd (Fin c → Fin a → F))
  have h : Measurable (Function.uncurry fun (p : Matrix (Fin c) (Fin b) F × Matrix (Fin b) (Fin a) F)
      (v : Matrix (Fin c) (Fin a) F) => v - p.1 * p.2) :=
    (jacquetShear (F := F)).measurable_toFun.snd
  exact (MeasurePreserving.id _).skew_product h
    (Filter.Eventually.of_forall fun p => (measurePreserving_sub_right _ (p.1 * p.2)).map_eq)

/-- The change of variables in the Jacquet measures is exact for every
common additive Haar measure on the field. -/
theorem measurePreserving_threeBlockJacquetChange :
    MeasurePreserving (threeBlockJacquetChange (F := F) (a := a) (b := b) (c := c))
      ((rectangularMeasure ν c (a + b)).prod (rectangularMeasure ν b a))
      ((rectangularMeasure ν c b).prod (rectangularMeasure ν (b + c) a)) := by
  let dX := rectangularMeasure ν c b
  let dY := rectangularMeasure ν c a
  let dZ := rectangularMeasure ν b a
  have h1 := (measurePreserving_swappedColumnSplit (a := a) (b := b) (c := c) ν).prod
    (MeasurePreserving.id dZ)
  have h2 := ((measurePreserving_prodAssoc dX dZ dY).symm).comp
    (((MeasurePreserving.id dX).prod
      (Measure.measurePreserving_swap (μ := dY) (ν := dZ))).comp
      (measurePreserving_prodAssoc dX dY dZ))
  have h4 := ((MeasurePreserving.id dX).prod
      (Measure.measurePreserving_swap (μ := dZ) (ν := dY))).comp
    (measurePreserving_prodAssoc dX dZ dY)
  have h5 := (MeasurePreserving.id dX).prod
    (measurePreserving_swappedRowSplit (a := a) (b := b) (c := c) ν).symm
  exact h5.comp (h4.comp ((measurePreserving_jacquetShear ν).comp (h2.comp h1)))

end Shear

end Langlands.Shahidi
