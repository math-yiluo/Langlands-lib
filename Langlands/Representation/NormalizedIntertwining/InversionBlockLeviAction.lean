import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Group.GL.BlockRadicalEntryMeasure
import Langlands.HarmonicAnalysis.RectangularFourierUnimodularTranslate

/-!
# Levi conjugation on the inversion coordinates

The target Levi acts separately on each rectangular inversion block.
Determinant norm one in each Levi factor makes this action preserve the
product measure used for the standard intertwining integral.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory
open HarmonicAnalysis (AdditiveHaarMeasure)

universe uF

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

section Coordinates

variable [TopologicalSpace F.Carrier] [IsTopologicalRing F.Carrier]
  [SecondCountableTopology F.Carrier] [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]

/-- Two-sided multiplication on a rectangular matrix, with its measurable inverse. -/
private def rectangularLeviEquiv {r s : ℕ}
    (A : GeneralLinear r F.Carrier) (D : GeneralLinear s F.Carrier) :
    Matrix (Fin r) (Fin s) F.Carrier ≃ᵐ Matrix (Fin r) (Fin s) F.Carrier where
  toFun X := A.val * X * D⁻¹.val
  invFun X := A⁻¹.val * X * D.val
  left_inv X := by
    change A⁻¹.val * (A.val * X * D⁻¹.val) * D.val = X
    calc
      _ = (A⁻¹.val * A.val) * X * (D⁻¹.val * D.val) := by
        simp only [Matrix.mul_assoc]
      _ = X := by simp
  right_inv X := by
    change A.val * (A⁻¹.val * X * D.val) * D⁻¹.val = X
    calc
      _ = (A.val * A⁻¹.val) * X * (D.val * D⁻¹.val) := by
        simp only [Matrix.mul_assoc]
      _ = X := by simp
  measurable_toFun :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  measurable_invFun :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable

/-- Conjugation by the target Levi in scalar inversion coordinates. -/
def inversionLeviAction (m : (permutedShape B σ).Levi F.Carrier) :
    (InversionCoordinates B σ → F.Carrier) ≃ᵐ (InversionCoordinates B σ → F.Carrier) :=
  let e := (permutedShape B σ).radicalPatternCurry F.Carrier
    (fun ij => σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1)
  (e.trans (MeasurableEquiv.piCongrRight fun ij =>
    rectangularLeviEquiv (F := F) (m ij.1.1.1) (m ij.1.1.2))).trans e.symm

/-- The coordinate action agrees with conjugation of the actual radical matrices. -/
theorem inversionRadical_inversionLeviAction
    (m : (permutedShape B σ).Levi F.Carrier)
    (x : InversionCoordinates B σ → F.Carrier) :
    inversionRadical B σ (inversionLeviAction B σ m x) =
      (permutedShape B σ).leviEmbedding F.Carrier m * inversionRadical B σ x *
        ((permutedShape B σ).leviEmbedding F.Carrier m)⁻¹ := by
  let C := permutedShape B σ
  let e := C.radicalCoordinates F.Carrier
  let extend (y : InversionCoordinates B σ → F.Carrier) : C.RadicalCoordinates F.Carrier :=
    fun ij a b => if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then y ⟨⟨ij, h⟩, (a, b)⟩ else 0
  have hext :
      extend (inversionLeviAction B σ m x) =
        e (C.leviAction F.Carrier m (e.symm (extend x))) := by
    funext ij
    change extend _ ij = C.radicalCoordinates F.Carrier
      (C.leviAction F.Carrier m ((C.radicalCoordinates F.Carrier).symm (extend x))) ij
    rw [C.radicalCoordinates_leviAction_symm]
    ext a b
    by_cases h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1
    · have hblock : extend x ij = fun a b => x ⟨⟨ij, h⟩, (a, b)⟩ := by
        ext a' b'
        dsimp only [extend]
        rw [dite_eq_left h]
      rw [hblock]
      change (if h' : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then
        inversionLeviAction B σ m x ⟨⟨ij, h'⟩, (a, b)⟩ else 0) = _
      rw [dite_eq_left h]
      rfl
    · have hblock : extend x ij = 0 := by
        ext a' b'
        dsimp only [extend]
        rw [dite_eq_right h]
        rfl
      rw [hblock, Matrix.mul_zero, Matrix.zero_mul]
      dsimp only [extend]
      rw [dite_eq_right h]
      rfl
  have hm := congrArg (fun z => (e.symm z).val.val) hext
  rw [e.symm_apply_apply] at hm
  exact hm

end Coordinates

/-- If each Levi factor has normalized determinant one, the product of the
field Haar measure over the inversion entries is invariant under conjugation. -/
theorem measurePreserving_inversionLeviAction (T : F.TopologicalData)
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (m : (permutedShape B σ).Levi F.Carrier)
    (hm : ∀ i, T.determinantNorm _ (m i) = 1) :
    letI := T.topology
    letI := isTopologicalRing T
    letI := T.secondCountableTopology
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    MeasurePreserving (inversionLeviAction B σ m)
      (Measure.pi fun _ : InversionCoordinates B σ => ν.measure)
      (Measure.pi fun _ : InversionCoordinates B σ => ν.measure) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := isTopologicalRing T
  let := T.secondCountableTopology
  let := T.fieldT2
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let C := permutedShape B σ
  let P (ij : C.UpperPair) := σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1
  let e := C.radicalPatternCurry F.Carrier P
  have hc : MeasurePreserving e (Measure.pi fun _ : InversionCoordinates B σ => ν.measure)
      (Measure.pi fun ij : InvertedPair B σ => C.radicalBlockEntryMeasure F.Carrier ν.measure ij.1) :=
    C.measurePreserving_radicalPatternCurry F.Carrier P ν.measure
  have hb (ij : InvertedPair B σ) :
      MeasurePreserving (rectangularLeviEquiv (F := F) (m ij.1.1.1) (m ij.1.1.2))
        (C.radicalBlockEntryMeasure F.Carrier ν.measure ij.1)
        (C.radicalBlockEntryMeasure F.Carrier ν.measure ij.1) := by
    exact HarmonicAnalysis.measurePreserving_rectangular_mul_mul T ν
      (m ij.1.1.1) (m ij.1.1.2)⁻¹ (hm _) (by rw [map_inv, hm, inv_one])
  exact (hc.symm e).comp ((measurePreserving_pi _ _ hb).comp hc)

end Langlands.NormalizedIntertwining
