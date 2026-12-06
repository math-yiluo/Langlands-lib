import Langlands.BaseChange.ContinuousParabolicConstantTerm
import Langlands.Group.GL.BlockUnipotentHaarProof
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed

/-! # The radical displacement in upper block coordinates -/

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace Langlands.BaseChange

open Langlands.GeneralLinear

universe u

variable {F : Type u} {n : ℕ} (B : BlockShape n)

local notation "M" => B.Levi F
local notation "U" => B.unipotentRadical F
local notation "V" => B.RadicalCoordinates F
local notation "coord" => B.radicalCoordinates F
local notation "point" => Equiv.symm (B.radicalCoordinates F)
local notation "V[" ij "]" => Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) F

section Coordinates

variable [Field F]

private def blockDistance (ij : B.UpperPair) : ℕ :=
  ij.1.2.val - ij.1.1.val

private theorem blockDistance_left_lt (ij : B.UpperPair)
    (k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2}) :
    blockDistance B ⟨(ij.1.1, k), k.2.1⟩ < blockDistance B ij := by
  have hi : ij.1.1.val < k.val.val := k.2.1
  have hj : k.val.val < ij.1.2.val := k.2.2
  unfold blockDistance
  dsimp
  omega

private theorem blockDistance_right_lt (ij : B.UpperPair)
    (k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2}) :
    blockDistance B ⟨(k, ij.1.2), k.2.2⟩ < blockDistance B ij := by
  have hi : ij.1.1.val < k.val.val := k.2.1
  have hj : k.val.val < ij.1.2.val := k.2.2
  unfold blockDistance
  dsimp
  omega

/-- The blockwise linear part `X_ij ↦ X_ij - m_i⁻¹ X_ij m_j` of the displacement. -/
def parabolicRadicalDisplacementLinearPart (m : M) : Module.End F V :=
  LinearMap.piMap fun ij =>
    { toFun := fun X => X - ((m ij.1.1)⁻¹).val * X * (m ij.1.2).val
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
      map_smul' := fun a X => by simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub] }

theorem parabolicRadicalDisplacementLinearPart_apply (m : M) (X : V) (ij : B.UpperPair) :
    parabolicRadicalDisplacementLinearPart B m X ij =
      X ij - ((m ij.1.1)⁻¹).val * X ij * (m ij.1.2).val :=
  rfl

private theorem radicalInverse_agree (u v : U) (ij : B.UpperPair)
    (h : ∀ kl : B.UpperPair, blockDistance B kl ≤ blockDistance B ij → coord u kl = coord v kl) :
    coord u⁻¹ ij = coord v⁻¹ ij := by
  generalize he : blockDistance B ij = d at *
  induction d using Nat.strong_induction_on generalizing ij with
  | h d ih =>
    rw [B.radicalCoordinates_inv F u ij.2, B.radicalCoordinates_inv F v ij.2, h ij he.le]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hl := blockDistance_left_lt B ij k
    have hr := blockDistance_right_lt B ij k
    rw [he] at hl hr
    rw [h _ hl.le, ih _ hr _ rfl (fun kl hkl => h kl (hkl.trans hr.le))]

private theorem radicalInverseCorrection_agree (u v : U) (ij : B.UpperPair)
    (h : ∀ kl : B.UpperPair, blockDistance B kl < blockDistance B ij → coord u kl = coord v kl) :
    coord u⁻¹ ij + coord u ij = coord v⁻¹ ij + coord v ij := by
  rw [B.radicalCoordinates_inv F u ij.2, B.radicalCoordinates_inv F v ij.2]
  have hs : (∑ k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2},
        coord u ⟨(ij.1.1, k), k.2.1⟩ * coord u⁻¹ ⟨(k, ij.1.2), k.2.2⟩) =
      (∑ k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2},
        coord v ⟨(ij.1.1, k), k.2.1⟩ * coord v⁻¹ ⟨(k, ij.1.2), k.2.2⟩ : V[ij]) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h _ (blockDistance_left_lt B ij k), radicalInverse_agree B u v ⟨(k, ij.1.2), k.2.2⟩
      (fun kl hkl => h kl (hkl.trans_lt (blockDistance_right_lt B ij k)))]
  rw [hs]
  abel

private theorem linearPart_agree_at_rev (m : M)
    (hinj : Function.Injective (parabolicRadicalDisplacementLinearPart B m))
    (X Y : V) (ij : B.UpperPair)
    (h : parabolicRadicalDisplacementLinearPart B m X ij =
      parabolicRadicalDisplacementLinearPart B m Y ij) :
    X ij = Y ij := by
  classical
  have he : parabolicRadicalDisplacementLinearPart B m (Pi.single ij (X ij)) =
      parabolicRadicalDisplacementLinearPart B m (Pi.single ij (Y ij)) := by
    funext kl
    by_cases hkl : kl = ij
    · subst kl
      simpa only [parabolicRadicalDisplacementLinearPart_apply, Pi.single_eq_same] using h
    · simp [parabolicRadicalDisplacementLinearPart_apply, Pi.single_eq_of_ne hkl]
  simpa using congrFun (hinj he) ij

private theorem parabolicRadicalDisplacement_eq_leviAction (m : M) (u : U) :
    parabolicRadicalDisplacement B m u = B.leviAction F m⁻¹ u⁻¹ * u := by
  apply Subtype.ext
  change _ = B.leviInParabolic F m⁻¹ * u.val⁻¹ * (B.leviInParabolic F m⁻¹)⁻¹ * u.val
  simp only [parabolicRadicalDisplacement, map_inv, inv_inv]

private theorem displacement_sub_linearPart (m : M) (u : U) (ij : B.UpperPair) :
    coord (parabolicRadicalDisplacement B m u) ij -
      parabolicRadicalDisplacementLinearPart B m (coord u) ij =
    ((m ij.1.1)⁻¹).val * (coord u⁻¹ ij + coord u ij) * (m ij.1.2).val +
      ∑ k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2},
        coord (B.leviAction F m⁻¹ u⁻¹) ⟨(ij.1.1, k), k.2.1⟩ *
          coord u ⟨(k, ij.1.2), k.2.2⟩ := by
  rw [parabolicRadicalDisplacement_eq_leviAction B, B.radicalCoordinates_mul F _ _ ij.2,
    B.radicalCoordinates_leviAction F, parabolicRadicalDisplacementLinearPart_apply]
  simp only [Pi.inv_apply, inv_inv, Matrix.mul_add, Matrix.add_mul]
  abel

/-- The correction to the linear part in a block at distance `j - i` depends
only on the blocks of strictly smaller distance. -/
theorem parabolicRadicalDisplacementCorrection_agree (m : M) (u v : U) (ij : B.UpperPair)
    (h : ∀ kl : B.UpperPair, kl.1.2.val - kl.1.1.val < ij.1.2.val - ij.1.1.val →
      coord u kl = coord v kl) :
    coord (parabolicRadicalDisplacement B m u) ij -
        parabolicRadicalDisplacementLinearPart B m (coord u) ij =
      coord (parabolicRadicalDisplacement B m v) ij -
        parabolicRadicalDisplacementLinearPart B m (coord v) ij := by
  rw [displacement_sub_linearPart, displacement_sub_linearPart,
    radicalInverseCorrection_agree B u v ij h]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [B.radicalCoordinates_leviAction F, B.radicalCoordinates_leviAction F,
    radicalInverse_agree B u v ⟨(ij.1.1, k), k.2.1⟩
      (fun kl hkl => h kl (hkl.trans_lt (blockDistance_left_lt B ij k))),
    h _ (blockDistance_right_lt B ij k)]

end Coordinates

section Archimedean

variable [NormedField F] [NormedAlgebra ℝ F]

/-- In upper block coordinates the displacement pushes product additive Haar
forward by the reciprocal absolute determinant of its real linear part. -/
def ArchimedeanRadicalDisplacementStatement [FiniteDimensional ℝ F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)] (m : M)
    (μ : (ij : B.UpperPair) → Measure (V[ij])) : Prop :=
  (∀ ij, (μ ij).IsAddHaarMeasure) →
    LinearMap.det ((parabolicRadicalDisplacementLinearPart B m).restrictScalars ℝ) ≠ 0 →
    ((Measure.pi μ).map point).map (parabolicRadicalDisplacement B m) =
      ENNReal.ofReal
        |(LinearMap.det ((parabolicRadicalDisplacementLinearPart B m).restrictScalars ℝ))⁻¹| •
        (Measure.pi μ).map point

variable [FiniteDimensional ℝ F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]

theorem map_parabolicRadicalDisplacement_coordinateHaar (m : M)
    (μ : (ij : B.UpperPair) → Measure (V[ij])) :
    ArchimedeanRadicalDisplacementStatement B m μ := by
  intro hμ hD
  let : ∀ ij, (μ ij).IsAddHaarMeasure := hμ
  let : ∀ ij : B.UpperPair, SecondCountableTopology (V[ij]) := fun ij =>
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let : ∀ ij : B.UpperPair, LocallyCompactSpace (V[ij]) := fun ij =>
    inferInstanceAs (LocallyCompactSpace (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let : ∀ ij : B.UpperPair, MeasurableAdd₂ (V[ij]) := fun ij => by infer_instance
  let : ∀ ij : B.UpperPair, MeasurableAdd (V[ij]) := fun ij => by infer_instance
  let : ∀ ij : B.UpperPair, SigmaFinite (μ ij) := fun ij => by infer_instance
  let bV : BorelSpace V := Pi.borelSpace
  let D := (parabolicRadicalDisplacementLinearPart B m).restrictScalars ℝ
  let e := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (show D.det ≠ 0 from hD))
  have he (X : V) : e X = D X := LinearMap.equivOfIsUnitDet_apply _ _
  have hDinj : Function.Injective (parabolicRadicalDisplacementLinearPart B m) := by
    intro X Y h
    apply e.injective
    rw [he, he]
    exact h
  let f : V → V := fun X =>
    coord (parabolicRadicalDisplacement B m (point (e.symm X))) - X
  let c := B.radicalCoordinatesHomeomorph F
  have hf : Continuous f :=
    (c.continuous.comp ((continuous_parabolicRadicalDisplacement B m).comp
      (c.symm.continuous.comp e.symm.toLinearMap.continuous_of_finiteDimensional))).sub
      continuous_id
  have hdep (ij : B.UpperPair) (X Y : V)
      (h : ∀ kl : B.UpperPair, blockDistance B kl < blockDistance B ij → X kl = Y kl) :
      f X ij = f Y ij := by
    have hX (Z : V) : parabolicRadicalDisplacementLinearPart B m (e.symm Z) = Z := by
      change D (e.symm Z) = Z
      rw [← he, e.apply_symm_apply]
    have h' (kl : B.UpperPair) (hkl : blockDistance B kl < blockDistance B ij) :
        e.symm X kl = e.symm Y kl :=
      linearPart_agree_at_rev B m hDinj _ _ kl (by rw [hX, hX, h kl hkl])
    simpa only [f, Pi.sub_apply, Equiv.apply_symm_apply, hX] using
      parabolicRadicalDisplacementCorrection_agree B m (point (e.symm X))
        (point (e.symm Y)) ij (by simpa only [blockDistance, Equiv.apply_symm_apply] using h')
  let T : V → V := fun X ij => f X ij + X ij
  have hT : MeasurePreserving T (Measure.pi μ) (Measure.pi μ) :=
    Langlands.HarmonicAnalysis.finiteTriangularTranslation B.UpperPair (fun ij => V[ij])
      μ (blockDistance B) f hf.measurable hdep
  have hcomp : parabolicRadicalDisplacement B m ∘ point = point ∘ T ∘ e := by
    funext X
    apply (coord).injective
    change coord (parabolicRadicalDisplacement B m (point X)) =
      coord (point (T (e X)))
    rw [Equiv.apply_symm_apply]
    funext ij
    change _ = (coord (parabolicRadicalDisplacement B m (point (e.symm (e X)))) ij -
      e X ij) + e X ij
    rw [e.symm_apply_apply, sub_add_cancel]
  have hme : Measurable e := e.toLinearMap.continuous_of_finiteDimensional.measurable
  have hs : (Measure.pi μ).map e =
      ENNReal.ofReal |(LinearMap.det D)⁻¹| • Measure.pi μ := by
    rw [show (e : V → V) = D from funext he]
    exact @Measure.map_linearMap_addHaar_eq_smul_addHaar V _ _ _ bV _
      (Measure.pi μ) (Measure.pi.isAddHaarMeasure μ) D hD
  have hpoint : Measurable (point : V → U) := c.symm.measurable
  rw [Measure.map_map (continuous_parabolicRadicalDisplacement B m).measurable hpoint,
    hcomp, ← Measure.map_map hpoint (hT.measurable.comp hme),
    ← Measure.map_map hT.measurable hme, hs, Measure.map_smul _ hT.measurable.aemeasurable,
    hT.map_eq, Measure.map_smul _ hpoint.aemeasurable]

end Archimedean

end Langlands.BaseChange
