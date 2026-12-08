import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylRadicalMeasures
import Langlands.Representation.NormalizedIntertwining.Archimedean.RectangularScaling
import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling

/-! # Levi conjugation of radical pattern coordinates over `ℝ` and `ℂ` -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory
open scoped ENNReal NNReal

variable {n : ℕ} {F : Type} [RCLike F]

/-- The factor `|det m_i|_F^{n_j} / |det m_j|_F^{n_i}` by which conjugation `X ↦ m_i⁻¹ X m_j`
scales Haar measure on the `(i, j)` block. -/
def orderedBlockScale (A : BlockShape n) (m : A.Levi F) (i j : Fin A.length) : ℝ≥0 :=
  Real.toNNReal ((‖((m i : Langlands.GeneralLinear (A.size i) F) :
      Matrix (Fin (A.size i)) (Fin (A.size i)) F).det‖ ^ Module.finrank ℝ F) ^ A.size j /
    (‖((m j : Langlands.GeneralLinear (A.size j) F) :
      Matrix (Fin (A.size j)) (Fin (A.size j)) F).det‖ ^ Module.finrank ℝ F) ^ A.size i)

variable [MeasurableSpace F] [BorelSpace F]

theorem blockMeasure_map_inverseAction (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] (μ : Measure F) [μ.IsAddHaarMeasure] (m : A.Levi F) :
    let ν (ij : Subtype P) := A.radicalBlockEntryMeasure F μ ij.val
    let f (ij : Subtype P) (X : A.RadicalBlock F ij.val) :=
      ((m ij.val.val.1)⁻¹).val * X * (m ij.val.val.2).val
    (Measure.pi ν).map (fun X ij => f ij (X ij)) =
      (∏ ij : Subtype P, orderedBlockScale A m ij.val.val.1 ij.val.val.2) • Measure.pi ν := by
  intro ν f
  have hf (ij : Subtype P) : Measurable (f ij) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hscale (ij : Subtype P) : (ν ij).map (f ij) =
      orderedBlockScale A m ij.val.val.1 ij.val.val.2 • ν ij := by
    let a := A.size ij.val.val.1
    let b := A.size ij.val.val.2
    let u : Matrix (Fin a) (Fin a) F := ((m ij.val.val.1)⁻¹).val
    let v : Matrix (Fin b) (Fin b) F := (m ij.val.val.2).val
    have hu : u.det ≠ 0 := ((m ij.val.val.1)⁻¹).isUnit.map Matrix.detMonoidHom |>.ne_zero
    have hv : v.det ≠ 0 := (m ij.val.val.2).isUnit.map Matrix.detMonoidHom |>.ne_zero
    have : (Measure.pi fun _ : Fin b => μ).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have : (Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b => μ).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure _
    have h := map_mulMulReal_addHaar (F := F) (α := Fin a) (ν := Fin b)
      (Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b => μ) u v hu hv
    have hfe : f ij = mulMulReal u v := rfl
    rw [hfe]
    change (Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b => μ).map (mulMulReal u v) = _
    rw [h]
    congr 1
    -- identify the scale
    have hdetinv : ‖u.det‖ = ‖((m ij.val.val.1 : Langlands.GeneralLinear a F) :
        Matrix (Fin a) (Fin a) F).det‖⁻¹ := by
      have h1 : u.det * ((m ij.val.val.1 : Langlands.GeneralLinear a F) :
          Matrix (Fin a) (Fin a) F).det = 1 := by
        rw [← Matrix.det_mul]
        change (((m ij.val.val.1)⁻¹ * m ij.val.val.1 : Langlands.GeneralLinear a F) :
          Matrix (Fin a) (Fin a) F).det = 1
        simp
      exact eq_inv_of_mul_eq_one_left (by rw [← norm_mul, h1, norm_one])
    rw [orderedBlockScale, ENNReal.ofReal, hdetinv]
    congr 2
    rw [inv_pow, inv_pow, div_eq_mul_inv, mul_inv, inv_inv]
    simp only [Fintype.card_fin]
    ring
  have : ∀ ij : Subtype P, SigmaFinite ((ν ij).map (f ij)) := fun ij => by
    rw [hscale]
    infer_instance
  rw [Measure.pi_map_pi (fun ij => (hf ij).aemeasurable)]
  simp_rw [hscale]
  exact HarmonicAnalysis.pi_nnreal_smul _ _

omit [MeasurableSpace F] [BorelSpace F] in
theorem leviAction_radicalPattern_inv (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] (m : A.Levi F) (X : A.RadicalPatternCoordinates F P) :
    A.leviAction F m⁻¹ (A.radicalPattern F P X) =
      A.radicalPattern F P (fun ij => ((m ij.val.val.1)⁻¹).val * X ij * (m ij.val.val.2).val) := by
  apply (A.radicalCoordinates F).injective
  funext ij
  rw [BlockShape.radicalCoordinates_leviAction]
  simp only [BlockShape.radicalPattern, Equiv.apply_symm_apply, Pi.inv_apply, inv_inv]
  by_cases h : P ij <;> simp [h]


/-- **Levi conjugation of conjugated pattern points.** If `g L g⁻¹` is the embedded Levi element
`m'` of the shape `A`, conjugating the points `g⁻¹ X(x) g` of a pattern `P` of `A` by `L⁻¹`
scales their integral by `∏_{(i,j) ∈ P} |det m'_i|^{n_j} / |det m'_j|^{n_i}`. -/
theorem lintegral_conjPatternPoint (A : BlockShape n) (P : A.UpperPair → Prop) [DecidablePred P]
    (μ : Measure F) [μ.IsAddHaarMeasure] (g L : Langlands.GeneralLinear n F) (m' : A.Levi F)
    (hL : g * L * g⁻¹ = A.leviEmbedding F m') :
    letI : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
    ∀ (f : Langlands.GeneralLinear n F → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (L⁻¹ * (g⁻¹ * scalarRadicalPattern A P x * g) * L)
          ∂(Measure.pi fun _ : A.RadicalPatternEntries P => μ) =
        ((∏ ij : Subtype P, orderedBlockScale A m' ij.val.val.1 ij.val.val.2 : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ x, f (g⁻¹ * scalarRadicalPattern A P x * g)
            ∂(Measure.pi fun _ : A.RadicalPatternEntries P => μ) := by
  let : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
  have : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
  intro f hf
  let L' := A.leviEmbedding F m'
  let ν : Measure (A.RadicalPatternCoordinates F P) :=
    Measure.pi fun ij : Subtype P => A.radicalBlockEntryMeasure F μ ij.val
  let ξ := Measure.pi fun _ : A.RadicalPatternEntries P => μ
  let C := A.radicalPatternCurry F P
  have hC : MeasurePreserving C ξ ν := A.measurePreserving_radicalPatternCurry F P μ
  let (ij : Subtype P) : SecondCountableTopology (A.RadicalBlock F ij.val) :=
    inferInstanceAs (SecondCountableTopology
      (Fin (A.size ij.val.val.1) → Fin (A.size ij.val.val.2) → F))
  let (ij : Subtype P) : BorelSpace (A.RadicalBlock F ij.val) :=
    inferInstanceAs (BorelSpace (Fin (A.size ij.val.val.1) → Fin (A.size ij.val.val.2) → F))
  let : BorelSpace (A.RadicalPatternCoordinates F P) := Pi.borelSpace
  let coord (X : A.RadicalPatternCoordinates F P) : A.RadicalPatternCoordinates F P := fun ij =>
    ((m' ij.val.val.1)⁻¹).val * X ij * (m' ij.val.val.2).val
  let point (X : A.RadicalPatternCoordinates F P) :=
    g⁻¹ * (A.radicalPattern F P X).val.val * g
  have hpoint : Continuous point :=
    (continuous_const.mul (continuous_subtype_val.comp (continuous_subtype_val.comp
      (A.continuous_radicalPattern F P)))).mul continuous_const
  have hpt (x : A.RadicalPatternEntries P → F) :
      g⁻¹ * scalarRadicalPattern A P x * g = point (C x) :=
    congrArg (fun z : Langlands.GeneralLinear n F => g⁻¹ * z * g)
      (scalarRadicalPattern_eq_radicalPattern (F := F) A P x)
  have hcoord : Measurable coord := by
    exact measurable_pi_iff.mpr fun ij =>
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable.comp
        (measurable_pi_apply ij)
  have hmul (X : A.RadicalPatternCoordinates F P) :
      L⁻¹ * point X * L = point (coord X) := by
    have h := leviAction_radicalPattern_inv A P m' X
    have hv := congrArg (fun z : A.unipotentRadical F => z.val.val) h
    simp only [map_inv] at hv
    change L⁻¹ * (g⁻¹ * (A.radicalPattern F P X).val.val * g) * L =
      g⁻¹ * (A.radicalPattern F P (coord X)).val.val * g
    rw [← hv]
    change _ = g⁻¹ * (L'⁻¹ * _ * L') * g
    have hL' : L' = g * L * g⁻¹ := hL.symm
    rw [hL']
    group
  have hscale : ν.map coord =
      (∏ ij : Subtype P, orderedBlockScale A m' ij.val.val.1 ij.val.val.2) • ν :=
    blockMeasure_map_inverseAction A P μ m'
  simp only [hpt, hmul]
  have hfp : Measurable (fun X => f (point X)) := hf.comp hpoint.measurable
  calc
    (∫⁻ x, f (point (coord (C x))) ∂ξ) =
        ∫⁻ X, f (point (coord X)) ∂ν := hC.lintegral_comp (hfp.comp hcoord)
    _ = ∫⁻ X, f (point X) ∂(ν.map coord) := (lintegral_map hfp hcoord).symm
    _ = (∏ ij : Subtype P, orderedBlockScale A m' ij.val.val.1 ij.val.val.2 : ℝ≥0) *
        ∫⁻ X, f (point X) ∂ν := by rw [hscale, lintegral_smul_measure]; rfl
    _ = _ := congrArg _ (hC.lintegral_comp hfp).symm

end Langlands.NormalizedIntertwining.Archimedean
