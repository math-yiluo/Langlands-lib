import Langlands.Group.GL.BlockRadicalEntryMeasure
import Langlands.Group.GL.BlockRadicalShear
import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.NormalizedIntertwining.Archimedean.RectangularHaarScaling

/-!
# Archimedean Haar scaling on the inversion radical

Conjugating the inversion radical by an inverse target Levi element changes its
entry-product measure by the product of the rectangular block factors.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N)
  (σ : Equiv.Perm (Fin B.length))

/-- The product of the pushforward factors of the inverted target blocks. -/
def inversionConjugationFactor (m : (permutedShape B σ).Levi F) : ℝ≥0 :=
  ∏ ij : InvertedPair B σ,
    (normalizedDeterminantAbs F _ (m ij.val.val.1) : ℝ≥0) ^ (permutedShape B σ).size ij.val.val.2 /
      (normalizedDeterminantAbs F _ (m ij.val.val.2) : ℝ≥0) ^ (permutedShape B σ).size ij.val.val.1

private theorem leviAction_radicalPattern_inv (A : BlockShape N)
    (P : A.UpperPair → Prop) [DecidablePred P]
    (m : A.Levi F) (X : A.RadicalPatternCoordinates F P) :
    A.leviAction F m⁻¹ (A.radicalPattern F P X) =
      A.radicalPattern F P (fun ij => ((m ij.val.val.1)⁻¹).val * X ij * (m ij.val.val.2).val) := by
  apply (A.radicalCoordinates F).injective
  funext ij
  rw [BlockShape.radicalCoordinates_leviAction]
  simp only [BlockShape.radicalPattern, Equiv.apply_symm_apply, Pi.inv_apply, inv_inv]
  by_cases h : P ij <;> simp [h]

variable [MeasurableSpace F] [BorelSpace F]

/-- Inverse Levi conjugation in the inversion coordinates multiplies the integral
by the product of the block scaling factors. -/
theorem integral_inversionRadical_inv_leviConj (μ : Measure F) [μ.IsAddHaarMeasure]
    (m : (permutedShape B σ).Levi F) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Langlands.GeneralLinear N F → E) (hφ : Continuous φ) :
    let L := (permutedShape B σ).leviEmbedding F m
    ∫ x : InversionCoordinates B σ → F, φ (L⁻¹ * inversionRadical F B σ x * L)
        ∂(Measure.pi fun _ => μ) =
      ((inversionConjugationFactor B σ m : ℝ≥0) : ℝ) •
        ∫ x : InversionCoordinates B σ → F, φ (inversionRadical F B σ x)
          ∂(Measure.pi fun _ => μ) := by
  have : ProperSpace F := FiniteDimensional.proper_rclike F F
  let A := permutedShape B σ
  let P (ij : A.UpperPair) : Prop := σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1
  let L := A.leviEmbedding F m
  let V := A.RadicalPatternCoordinates F P
  let C := A.radicalPatternCurry F P
  let ξ := Measure.pi fun _ : InversionCoordinates B σ => μ
  let νBlock (ij : InvertedPair B σ) := A.radicalBlockEntryMeasure F μ ij.val
  let ν : Measure V := Measure.pi νBlock
  let point (X : V) : Langlands.GeneralLinear N F := (A.radicalPattern F P X).val.val
  let f (ij : InvertedPair B σ) (X : A.RadicalBlock F ij.val) :=
    ((m ij.val.val.1)⁻¹).val * X * (m ij.val.val.2).val
  let coord (X : V) : V := fun ij => f ij (X ij)
  let (ij : InvertedPair B σ) : BorelSpace (A.RadicalBlock F ij.val) :=
    inferInstanceAs (BorelSpace (Fin (A.size ij.val.val.1) → Fin (A.size ij.val.val.2) → F))
  let (ij : InvertedPair B σ) : SecondCountableTopology (A.RadicalBlock F ij.val) :=
    inferInstanceAs
      (SecondCountableTopology (Fin (A.size ij.val.val.1) → Fin (A.size ij.val.val.2) → F))
  have : OpensMeasurableSpace V :=
    inferInstanceAs (OpensMeasurableSpace ((ij : InvertedPair B σ) → A.RadicalBlock F ij.val))
  have : SecondCountableTopology V :=
    inferInstanceAs (SecondCountableTopology ((ij : InvertedPair B σ) → A.RadicalBlock F ij.val))
  have hC : MeasurePreserving C ξ ν := A.measurePreserving_radicalPatternCurry F P μ
  have hpt (x : InversionCoordinates B σ → F) : inversionRadical F B σ x = point (C x) := by
    change A.radicalMatrix F _ = A.radicalMatrix F _
    congr 1
    funext ij a b
    by_cases h : P ij
    · rw [dite_eq_left h, dite_eq_left h, BlockShape.radicalPatternCurry_apply]
    · rw [dite_eq_right h, dite_eq_right h, Matrix.zero_apply]
  have hf (ij : InvertedPair B σ) : Measurable (f ij) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hcoord : Measurable coord :=
    measurable_pi_iff.mpr fun ij => (hf ij).comp (measurable_pi_apply ij)
  have hscale (ij : InvertedPair B σ) : (νBlock ij).map (f ij) =
      ((normalizedDeterminantAbs F _ (m ij.val.val.1) : ℝ≥0) ^ A.size ij.val.val.2 /
        (normalizedDeterminantAbs F _ (m ij.val.val.2) : ℝ≥0) ^ A.size ij.val.val.1) • νBlock ij :=
    map_rectangular_inverse_mul_addHaar _ _ _
  let (ij : InvertedPair B σ) : SigmaFinite ((νBlock ij).map (f ij)) := by
    rw [hscale]
    infer_instance
  have hν : ν.map coord = inversionConjugationFactor B σ m • ν := by
    change (Measure.pi νBlock).map (fun X ij => f ij (X ij)) = _
    rw [Measure.pi_map_pi (fun ij => (hf ij).aemeasurable)]
    simp_rw [hscale]
    exact HarmonicAnalysis.pi_nnreal_smul _ _
  have hconj (X : V) : L⁻¹ * point X * L = point (coord X) := by
    have h := leviAction_radicalPattern_inv A P m X
    have h' := congrArg (fun z : A.unipotentRadical F => z.val.val) h
    change A.leviEmbedding F m⁻¹ * point X * (A.leviEmbedding F m⁻¹)⁻¹ = point (coord X) at h'
    simpa only [L, map_inv, inv_inv] using h'
  have hfp : Continuous (φ ∘ point) :=
    hφ.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (A.continuous_radicalPattern F P)))
  change (∫ x, φ (L⁻¹ * inversionRadical F B σ x * L) ∂ξ) =
    ((inversionConjugationFactor B σ m : ℝ≥0) : ℝ) •
      ∫ x, φ (inversionRadical F B σ x) ∂ξ
  simp only [hpt, hconj]
  rw [hC.integral_comp' (fun X => φ (point (coord X))),
    hC.integral_comp' (fun X => φ (point X))]
  calc
    (∫ X, φ (point (coord X)) ∂ν) = ∫ X, φ (point X) ∂(ν.map coord) :=
      (integral_map_of_stronglyMeasurable hcoord hfp.stronglyMeasurable).symm
    _ = _ := by rw [hν, integral_smul_nnreal_measure]; rfl

end Langlands.NormalizedIntertwining.Archimedean
