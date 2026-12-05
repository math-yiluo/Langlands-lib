import Langlands.Group.GL.BlockRadicalEntryMeasure
import Langlands.Group.GL.BlockRadicalShear
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # Weyl transport on the order-preserving upper blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The source upper pairs that remain upper after reordering the blocks by `e`. -/
abbrev sourceNoninversion (B : BlockShape n) (e : Equiv.Perm (Fin B.length))
    (ij : B.UpperPair) : Prop :=
  ¬ e.symm ij.val.2 < e.symm ij.val.1

/-- The target upper pairs that come from source upper pairs. -/
abbrev targetNoninversion (B : BlockShape n) (e : Equiv.Perm (Fin B.length))
    (ij : (B.permute e).UpperPair) : Prop :=
  ¬ e ij.val.2 < e ij.val.1

private theorem sourceNoninversion_iff (B : BlockShape n) (e : Equiv.Perm (Fin B.length))
    (ij : B.UpperPair) :
    sourceNoninversion B e ij ↔ e.symm ij.val.1 < e.symm ij.val.2 :=
  ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (e.symm.injective.ne ij.property.ne),
    fun h => h.not_gt⟩

private theorem targetNoninversion_iff (B : BlockShape n) (e : Equiv.Perm (Fin B.length))
    (ij : (B.permute e).UpperPair) :
    targetNoninversion B e ij ↔ e ij.val.1 < e ij.val.2 :=
  ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (e.injective.ne ij.property.ne),
    fun h => h.not_gt⟩

/-- Read a target upper pair in the original order when the two orders agree. -/
def noninversionPairEquiv (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    Subtype (targetNoninversion B e) ≃ Subtype (sourceNoninversion B e) where
  toFun ij := ⟨⟨(e ij.val.val.1, e ij.val.val.2), (targetNoninversion_iff B e ij.val).mp
    ij.property⟩, fun h => ij.val.property.not_gt
      ((e.symm_apply_apply _).ge.trans_lt (h.trans_le (e.symm_apply_apply _).le))⟩
  invFun ij := ⟨⟨(e.symm ij.val.val.1, e.symm ij.val.val.2),
    (sourceNoninversion_iff B e ij.val).mp ij.property⟩, fun h => ij.val.property.not_gt
      ((e.apply_symm_apply _).ge.trans_lt (h.trans_le (e.apply_symm_apply _).le))⟩
  left_inv ij := Subtype.ext (Subtype.ext
    (Prod.ext (e.symm_apply_apply ij.val.val.1) (e.symm_apply_apply ij.val.val.2)))
  right_inv ij := Subtype.ext (Subtype.ext
    (Prod.ext (e.apply_symm_apply ij.val.val.1) (e.apply_symm_apply ij.val.val.2)))

/-- The same correspondence for scalar entries, keeping their position inside each block. -/
def noninversionEntryEquiv (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    (B.permute e).RadicalPatternEntries (targetNoninversion B e) ≃
      B.RadicalPatternEntries (sourceNoninversion B e) :=
  Equiv.sigmaCongrLeft
    (β := fun ij : Subtype (sourceNoninversion B e) =>
      Fin (B.size ij.val.val.1) × Fin (B.size ij.val.val.2))
    (noninversionPairEquiv B e)

/-- Convert scalar coordinates with a specified support to a matrix in the upper radical. -/
def scalarRadicalPattern (B : BlockShape n)
    (P : B.UpperPair → Prop) [DecidablePred P]
    (x : B.RadicalPatternEntries P → F.Carrier) : GeneralLinear n F.Carrier :=
  B.radicalMatrix F.Carrier fun ij a b => if h : P ij then x ⟨⟨ij, h⟩, (a, b)⟩ else 0

/-- Grouping the scalar positions and filling the same blocks gives the same matrix. -/
theorem scalarRadicalPattern_eq_radicalPattern [MeasurableSpace F.Carrier]
    (B : BlockShape n) (P : B.UpperPair → Prop) [DecidablePred P]
    (x : B.RadicalPatternEntries P → F.Carrier) :
    scalarRadicalPattern B P x =
      ((B.radicalPattern F.Carrier P (B.radicalPatternCurry F.Carrier P x) :
        B.parabolic F.Carrier) : GeneralLinear n F.Carrier) := by
  change B.radicalMatrix F.Carrier _ = B.radicalMatrix F.Carrier _
  congr 1
  funext ij a b
  by_cases h : P ij
  · rw [dite_eq_left h, dite_eq_left h, BlockShape.radicalPatternCurry_apply]
  · rw [dite_eq_right h, dite_eq_right h, Matrix.zero_apply]

/-- Weyl transport reindexes the scalar entries and multiplies them by their original
row and column signs. -/
def signedNoninversionReindex (B : BlockShape n) (e : Equiv.Perm (Fin B.length))
    (x : B.RadicalPatternEntries (sourceNoninversion B e) → F.Carrier)
    (q : (B.permute e).RadicalPatternEntries (targetNoninversion B e)) : F.Carrier :=
  let r := noninversionEntryEquiv B e q
  titsDiagonalEntry F (B.blockPermutation e) (B.index r.1.val.val.1 r.2.1) *
    x r * titsDiagonalEntry F (B.blockPermutation e) (B.index r.1.val.val.2 r.2.2)

/-- On upper blocks whose order is preserved, conjugation by the signed block
permutation acts by the signed reindexing of scalar coordinates. -/
theorem titsLift_conj_scalarRadicalPattern (B : BlockShape n)
    (e : Equiv.Perm (Fin B.length))
    (x : B.RadicalPatternEntries (sourceNoninversion B e) → F.Carrier) :
    titsLift F (B.blockPermutation e) * scalarRadicalPattern B (sourceNoninversion B e) x *
        (titsLift F (B.blockPermutation e))⁻¹ =
      scalarRadicalPattern (B.permute e) (targetNoninversion B e)
        (signedNoninversionReindex B e x) := by
  let A := B.permute e
  let τ := B.blockPermutation e
  let w := titsLift F τ
  let y := signedNoninversionReindex B e x
  let X : B.RadicalCoordinates F.Carrier :=
    fun ij a b => if h : sourceNoninversion B e ij then x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  let Y : A.RadicalCoordinates F.Carrier :=
    fun ij a b => if h : targetNoninversion B e ij then y ⟨⟨ij, h⟩, (a, b)⟩ else 0
  apply Units.ext
  ext r s
  obtain ⟨⟨i, a⟩, rfl⟩ := A.indexEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := A.indexEquiv.surjective s
  change (w * B.radicalMatrix F.Carrier X * w⁻¹ : GeneralLinear n F.Carrier)
    (A.index i a) (A.index j b) = A.radicalMatrix F.Carrier Y (A.index i a) (A.index j b)
  let sa := titsDiagonalEntry F τ (B.index (e i) a)
  let sb := titsDiagonalEntry F τ (B.index (e j) b)
  refine (congrArg₂
    (fun r s => (w * B.radicalMatrix F.Carrier X * w⁻¹ : GeneralLinear n F.Carrier) r s)
    (B.blockPermutation_index e i a).symm (B.blockPermutation_index e j b).symm).trans ?_
  refine (titsLift_conj_entry τ (B.radicalMatrix F.Carrier X) (B.index (e i) a)
    (B.index (e j) b)).trans ?_
  change sa * B.radicalMatrix F.Carrier X (B.index (e i) a) (B.index (e j) b) * sb =
    A.radicalMatrix F.Carrier Y (A.index i a) (A.index j b)
  rcases lt_trichotomy i j with hij | rfl | hij
  · let ij : A.UpperPair := ⟨(i, j), hij⟩
    refine Eq.trans ?_ (A.radicalMatrix_apply_upper F.Carrier Y hij a b).symm
    rcases (e.injective.ne hij.ne).lt_or_gt with he | he
    · have hY : targetNoninversion B e ij := he.not_gt
      let kl : B.UpperPair := ⟨(e i, e j), he⟩
      have hX : sourceNoninversion B e kl := (noninversionPairEquiv B e ⟨ij, hY⟩).property
      have hXval := (B.radicalMatrix_apply_upper F.Carrier X he a b).trans (dite_eq_left hX)
      refine (congrArg (fun z => sa * z * sb) hXval).trans ?_
      calc
        _ = y ⟨⟨ij, hY⟩, (a, b)⟩ := rfl
        _ = _ := (show Y ij a b = y ⟨⟨ij, hY⟩, (a, b)⟩ from dite_eq_left hY).symm
    · have hY : ¬targetNoninversion B e ij := fun h => h he
      have hXval := B.radicalMatrix_apply_lower F.Carrier X he a b
      calc
        _ = sa * 0 * sb := congrArg (fun z => sa * z * sb) hXval
        _ = 0 := by rw [mul_zero, zero_mul]
        _ = Y ij a b := (show Y ij a b = 0 from dite_eq_right hY).symm
  · have hXval := B.radicalMatrix_apply_same F.Carrier X (e i) a b
    have hYval := A.radicalMatrix_apply_same F.Carrier Y i a b
    by_cases hab : a = b
    · subst b
      have hXone := hXval.trans (ite_eq_left rfl)
      have hYone := hYval.trans (ite_eq_left rfl)
      refine (congrArg (fun z => sa * z * sb) hXone).trans (Eq.trans ?_ hYone.symm)
      rw [mul_one]
      exact titsDiagonalEntry_mul_self τ (B.index (e i) a)
    · have hXzero := hXval.trans (ite_eq_right hab)
      have hYzero := hYval.trans (ite_eq_right hab)
      exact (congrArg (fun z => sa * z * sb) hXzero).trans
        ((by rw [mul_zero, zero_mul] : sa * 0 * sb = 0).trans hYzero.symm)
  · refine Eq.trans ?_ (A.radicalMatrix_apply_lower F.Carrier Y hij a b).symm
    have hXval : B.radicalMatrix F.Carrier X (B.index (e i) a) (B.index (e j) b) = 0 := by
      rcases (e.injective.ne hij.ne.symm).lt_or_gt with he | he
      · let kl : B.UpperPair := ⟨(e i, e j), he⟩
        have hkl : ¬sourceNoninversion B e kl := by
          intro h
          have hlt := (sourceNoninversion_iff B e kl).mp h
          exact hij.not_gt
            ((e.symm_apply_apply _).ge.trans_lt (hlt.trans_le (e.symm_apply_apply _).le))
        exact (B.radicalMatrix_apply_upper F.Carrier X he a b).trans (dite_eq_right hkl)
      · exact B.radicalMatrix_apply_lower F.Carrier X he a b
    exact (congrArg (fun z => sa * z * sb) hXval).trans (by rw [mul_zero, zero_mul])

private theorem measurePreserving_signedReindex {R ι κ : Type*}
    [CommRing R] [MeasurableSpace R] [MeasurableNeg R] [Fintype ι] [Fintype κ]
    (μ : Measure R) [SigmaFinite μ] [μ.IsNegInvariant]
    (r : κ ≃ ι) (a b : κ → ℕ) :
    MeasurePreserving (fun (x : ι → R) j => (-1) ^ a j * x (r j) * (-1) ^ b j)
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ) := by
  have hr : MeasurePreserving (fun (x : ι → R) (j : κ) => x (r j))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ) := by
    convert measurePreserving_piCongrLeft (α := fun _ : κ => R) (fun _ => μ) r.symm using 1
    funext x j
    obtain ⟨i, rfl⟩ := r.symm.surjective j
    simpa only [Equiv.apply_symm_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply r.symm (β := fun _ : κ => R) x i).symm
  have hs (j : κ) : MeasurePreserving (fun z : R => (-1) ^ (a j + b j) * z) μ μ := by
    rcases Nat.even_or_odd (a j + b j) with h | h
    · simp only [h.neg_one_pow, one_mul]
      exact MeasurePreserving.id μ
    · simpa only [h.neg_one_pow, neg_one_mul] using Measure.measurePreserving_neg μ
  convert (measurePreserving_pi (fun _ => μ) (fun _ => μ) hs).comp hr using 1
  funext x j
  simp only [Function.comp_apply, pow_add]
  ac_rfl

/-- Independent copies of a sigma-finite scalar measure invariant under negation
are preserved by signed Weyl transport. -/
theorem measurePreserving_signedNoninversionReindex [MeasurableSpace F.Carrier]
    [MeasurableNeg F.Carrier] (μ : Measure F.Carrier) [SigmaFinite μ] [μ.IsNegInvariant]
    (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    MeasurePreserving (signedNoninversionReindex (F := F) B e)
      (Measure.pi fun _ : B.RadicalPatternEntries (sourceNoninversion B e) => μ)
      (Measure.pi fun _ : (B.permute e).RadicalPatternEntries (targetNoninversion B e) => μ) :=
  measurePreserving_signedReindex μ (noninversionEntryEquiv B e)
    (fun q => let r := noninversionEntryEquiv B e q
      titsExponent (B.blockPermutation e) (B.index r.1.val.val.1 r.2.1))
    (fun q => let r := noninversionEntryEquiv B e q
      titsExponent (B.blockPermutation e) (B.index r.1.val.val.2 r.2.2))

end Langlands.NormalizedIntertwining
