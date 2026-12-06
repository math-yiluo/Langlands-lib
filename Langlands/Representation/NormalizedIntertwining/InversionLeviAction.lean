import Langlands.Group.GL.BlockRadicalEntryMeasure
import Langlands.HarmonicAnalysis.PadicRectangularHaarScalingProof
import Langlands.Representation.NormalizedIntertwining.RefinementTestSeparation

/-! # Levi conjugation on the inversion coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

local notation "D" => permutedShape B σ
local notation "X" => (InversionCoordinates B σ → F.Carrier)

private def inversionBlock (x : X) (ij : InvertedPair B σ) :
    Matrix (Fin ((D).size ij.val.val.1)) (Fin ((D).size ij.val.val.2)) F.Carrier :=
  fun a b => x ⟨ij, (a, b)⟩

private def inversionBlocks (x : X) : (D).RadicalCoordinates F.Carrier :=
  fun ij a b => if h : σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0

private theorem inversionBlocks_apply (x : X) (ij : (D).UpperPair) :
    inversionBlocks B σ x ij =
      if h : σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1 then inversionBlock B σ x ⟨ij, h⟩ else 0 := by
  ext a b
  unfold inversionBlocks
  by_cases h : σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

/-- In the coordinates of the permuted shape, Levi conjugation multiplies each
inverted block on the left and on the inverse right. -/
def inversionConjugation (m : (D).Levi F.Carrier) (x : X) : X :=
  fun ⟨ij, a, b⟩ =>
    ((m ij.val.val.1).val * inversionBlock B σ x ij * ((m ij.val.val.2)⁻¹).val) a b

private theorem inversionRadical_injective : Function.Injective (inversionRadical (F := F) B σ) := by
  intro x y h
  funext ⟨ij, a, b⟩
  have h' := congrArg (fun g : GeneralLinear N F.Carrier =>
    g ((D).index ij.val.val.1 a) ((D).index ij.val.val.2 b)) h
  change (D).radicalMatrix F.Carrier (inversionBlocks B σ x) _ _ =
    (D).radicalMatrix F.Carrier (inversionBlocks B σ y) _ _ at h'
  rw [(D).radicalMatrix_apply_upper F.Carrier _ ij.val.property,
    (D).radicalMatrix_apply_upper F.Carrier _ ij.val.property] at h'
  rw [inversionBlocks_apply, inversionBlocks_apply, dite_eq_left ij.property,
    dite_eq_left ij.property] at h'
  exact h'

/-- The coordinate action represents conjugation of the inversion radical. -/
theorem inversionRadical_conj (m : (D).Levi F.Carrier) (x : X) :
    inversionRadical B σ (inversionConjugation B σ m x) =
      (D).leviEmbedding F.Carrier m * inversionRadical B σ x * ((D).leviEmbedding F.Carrier m)⁻¹ := by
  change (((D).radicalCoordinates F.Carrier).symm
      (inversionBlocks B σ (inversionConjugation B σ m x))).val.val =
    ((D).leviAction F.Carrier m
      (((D).radicalCoordinates F.Carrier).symm (inversionBlocks B σ x))).val.val
  apply congrArg (fun u : (D).unipotentRadical F.Carrier => u.val.val)
  apply ((D).radicalCoordinates F.Carrier).injective
  rw [Equiv.apply_symm_apply]
  funext ij
  rw [(D).radicalCoordinates_leviAction_symm]
  by_cases h : σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1
  · rw [inversionBlocks_apply, inversionBlocks_apply, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [inversionBlocks_apply, inversionBlocks_apply, dite_eq_right h, dite_eq_right h,
      Matrix.mul_zero, Matrix.zero_mul]

private theorem inversionConjugation_inv (m : (D).Levi F.Carrier) (x : X) :
    inversionConjugation B σ m⁻¹ (inversionConjugation B σ m x) = x := by
  apply inversionRadical_injective B σ
  rw [inversionRadical_conj, inversionRadical_conj, map_inv]
  group

variable (T : F.TopologicalData)

/-- Levi conjugation is jointly continuous in the Levi and inversion coordinates. -/
theorem continuous_inversionConjugation :
    letI := T.topology
    Continuous (fun z : (D).Levi F.Carrier × X => inversionConjugation B σ z.1 z.2) := by
  let := T.topology
  let := isTopologicalRing T
  apply continuous_pi
  rintro ⟨ij, a, b⟩
  have hi : Continuous (fun z : (D).Levi F.Carrier × X => (z.1 ij.val.val.1).val) :=
    Units.continuous_val.comp ((continuous_apply _).comp continuous_fst)
  have hj : Continuous (fun z : (D).Levi F.Carrier × X => ((z.1 ij.val.val.2)⁻¹).val) :=
    Units.continuous_val.comp (((continuous_apply _).comp continuous_fst).inv)
  have hx : Continuous (fun z : (D).Levi F.Carrier × X => inversionBlock B σ z.2 ij) :=
    continuous_matrix fun a b =>
      (continuous_apply (⟨ij, (a, b)⟩ : InversionCoordinates B σ)).comp continuous_snd
  exact ((hi.matrix_mul hx).matrix_mul hj).matrix_elem a b

/-- The actual matrix in the inversion coordinates depends continuously on them. -/
theorem continuous_inversionRadical :
    letI := T.topology
    Continuous (inversionRadical (F := F) B σ) := by
  let := T.topology
  let := isTopologicalRing T
  have h : Continuous (inversionBlocks (F := F) B σ) := by
    apply continuous_pi
    intro ij
    by_cases h : σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1
    · rw [show (fun x : X => inversionBlocks B σ x ij) =
          (fun x : X => inversionBlock B σ x ⟨ij, h⟩) from
          funext fun x => (inversionBlocks_apply B σ x ij).trans (dite_eq_left h)]
      exact continuous_matrix fun a b =>
        continuous_apply (⟨⟨ij, h⟩, (a, b)⟩ : InversionCoordinates B σ)
    · rw [show (fun x : X => inversionBlocks B σ x ij) = (fun _ : X => 0) from
          funext fun x => (inversionBlocks_apply B σ x ij).trans (dite_eq_right h)]
      exact continuous_const
  exact (continuous_subtype_val.comp continuous_subtype_val).comp
    (((D).continuous_radicalCoordinates_symm F.Carrier).comp h)

/-- The class of an inversion-coordinate matrix in the left quotient is continuous. -/
theorem continuous_inversionQuotientPoint :
    letI := T.topology
    Continuous (inversionQuotientPoint (F := F) B σ) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let w := weylRepresentative (F := F) B σ
  have h : Continuous (fun x : X => w⁻¹ * inversionRadical B σ x * (w⁻¹)⁻¹) :=
    (continuous_const.mul (continuous_inversionRadical B σ T)).mul continuous_const
  exact continuous_quotient_mk'.comp (h.subtype_mk _)

variable [MeasurableSpace F.Carrier]

/-- The change of variables on the inversion entries has inverse conjugation
by the inverse Levi element. -/
def inversionConjugationEquiv (m : (D).Levi F.Carrier) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier], X ≃ᵐ X := by
  letI := T.topology
  intro _
  let := T.secondCountableTopology
  let hcont := continuous_inversionConjugation B σ T
  refine ⟨⟨inversionConjugation B σ m, inversionConjugation B σ m⁻¹,
    inversionConjugation_inv B σ m, ?_⟩, ?_, ?_⟩
  · intro x
    simpa only [inv_inv] using inversionConjugation_inv B σ m⁻¹ x
  · exact (hcont.comp (continuous_const.prodMk continuous_id)).measurable
  · exact (hcont.comp (continuous_const.prodMk continuous_id)).measurable

/-- Every inverted block has Jacobian one under conjugation by the compact Levi,
so the action preserves the product of the additive Haar measures. -/
theorem measurePreserving_inversionConjugation (μ : Measure F.Carrier) (m : maximalCompactLevi T D) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
      MeasurePreserving (inversionConjugationEquiv B σ T m.val)
        (Measure.pi fun _ : InversionCoordinates B σ => μ)
        (Measure.pi fun _ : InversionCoordinates B σ => μ) := by
  let := T.topology
  intro _ _
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.secondCountableTopology
  let : MeasurableAdd₂ F.Carrier := ⟨continuous_add.measurable⟩
  let ν (ij : InvertedPair B σ) := (D).radicalBlockEntryMeasure F.Carrier μ ij.val
  let f (ij : InvertedPair B σ)
      (x : Matrix (Fin ((D).size ij.val.val.1)) (Fin ((D).size ij.val.val.2)) F.Carrier) :=
    (m.val ij.val.val.1).val * x * ((m.val ij.val.val.2)⁻¹).val
  have hf (ij : InvertedPair B σ) : MeasurePreserving (f ij) (ν ij) (ν ij) := by
    have hcont : Continuous (f ij) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine ⟨hcont.measurable, ?_⟩
    have hscale := padicRectangularHaarScalingStatement p F T
      ((D).size ij.val.val.1) ((D).size ij.val.val.2) (ν ij) (m.val ij.val.val.1) (m.val ij.val.val.2)
    rw [determinantNorm_eq_one_of_mem_integralSubgroup (T := T) _ (m.prop _ (Set.mem_univ _)),
      determinantNorm_eq_one_of_mem_integralSubgroup (T := T) _ (m.prop _ (Set.mem_univ _))] at hscale
    simpa only [Units.val_one, one_pow, div_one, inv_one, one_smul] using hscale
  let e := (D).radicalPatternCurry F.Carrier (fun ij => σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1)
  have he := (D).measurePreserving_radicalPatternCurry F.Carrier
    (fun ij => σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1) μ
  exact (he.symm e).comp ((measurePreserving_pi ν ν hf).comp he)

end Langlands.NormalizedIntertwining
