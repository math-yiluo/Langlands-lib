import Langlands.Representation.NormalizedIntertwining.WeylBlockModulus
import Langlands.Representation.NormalizedIntertwining.WeylRadicalMeasures
import Langlands.Group.GL.SingletonBlocks

/-! # Inverse Levi conjugation on the Weyl radical measures -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory
open scoped BigOperators ENNReal NNReal

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))

/-- The target Levi modulus pulled back to the shared ambient Levi. -/
def targetLeviModulus : B.leviSubgroup F.Carrier →* ℝ≥0ˣ where
  toFun m := T.leviModulus (permutedShape B σ) (permutedLeviEquiv B σ
    ((B.leviEquiv F.Carrier).symm m))
  map_one' := by
    rw [map_one]
    exact (T.leviModulus (permutedShape B σ)).map_one
  map_mul' m m' := by
    rw [map_mul]
    exact (T.leviModulus (permutedShape B σ)).map_mul _ _

/-- The pulled-back modulus is continuous on the ambient Levi. -/
theorem continuous_targetLeviModulus :
    letI := T.topology
    Continuous (targetLeviModulus T B σ) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have hr : Continuous (permutedLeviEquiv (F := F) B σ) :=
    continuous_pi fun i => continuous_apply (σ⁻¹ i)
  exact (T.continuous_leviModulus (permutedShape B σ)).comp
    (hr.comp (B.leviEquivContinuous F.Carrier).symm.continuous)

/-- The pulled-back modulus is one on the integral part of the Levi. -/
theorem targetLeviModulus_eq_one_of_mem_maximalCompact (m : B.leviSubgroup F.Carrier)
    (hm : (m : GeneralLinear n F.Carrier) ∈ maximalCompact T n) :
    targetLeviModulus T B σ m = 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let A := permutedShape B σ
  let w := weylRepresentative (F := F) B σ
  let m₀ := (B.leviEquiv F.Carrier).symm m
  let m' := permutedLeviEquiv B σ m₀
  have hw : w ∈ maximalCompact T n := weylRepresentative_mem_maximalCompact T B σ
  have hm₀ : B.leviEmbedding F.Carrier m₀ = m := congrArg Subtype.val
    ((B.leviEquiv F.Carrier).apply_symm_apply m)
  have hm' : A.leviEmbedding F.Carrier m' ∈ maximalCompact T n := by
    have hL : w * B.leviEmbedding F.Carrier m₀ * w⁻¹ = A.leviEmbedding F.Carrier m' :=
      weylRepresentative_conj_leviEmbedding B σ m₀
    rw [← hL, hm₀]
    exact (maximalCompact T n).mul_mem ((maximalCompact T n).mul_mem hw hm)
      ((maximalCompact T n).inv_mem hw)
  have hunit (i : Fin A.length) : T.determinantNorm (A.size i) (m' i) = 1 := by
    apply T.determinantNorm_eq_one_of_mem_compact (A.size i) (maximalCompact T (A.size i))
      (BaseChange.TwistedVanDijk.isCompact_integralGL (A.size i))
    exact (BaseChange.TwistedVanDijk.leviEmbedding_mem_integralGL_iff A m').mp hm' i
  change T.leviModulus A m' = 1
  simp [T.leviModulus_apply, hunit]

private theorem inverse_orderedBlockModulus (m : B.Levi F.Carrier) (i j : Fin B.length) :
    (orderedBlockModulus T B m⁻¹ i j)⁻¹ = orderedBlockModulus T B m i j := by
  simp only [orderedBlockModulus, Pi.inv_apply, map_inv, inv_pow, inv_div_inv, inv_div]

variable [MeasurableSpace F.Carrier]

private theorem productBlockMeasure_map_inverseAction (P : B.UpperPair → Prop)
    [DecidablePred P] (μ : Measure F.Carrier) (m : B.Levi F.Carrier) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
    let ν (ij : Subtype P) := B.radicalBlockEntryMeasure F.Carrier μ ij.val
    let f (ij : Subtype P) (X : B.RadicalBlock F.Carrier ij.val) :=
      ((m ij.val.val.1)⁻¹).val * X * (m ij.val.val.2).val
    (Measure.pi ν).map (fun X ij => f ij (X ij)) =
      (∏ ij : Subtype P, (orderedBlockModulus T B m ij.val.val.1 ij.val.val.2 : ℝ≥0)) •
        Measure.pi ν := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  intro _ _
  let Block (ij : Subtype P) := B.RadicalBlock F.Carrier ij.val
  let (ij : Subtype P) : SecondCountableTopology (Block ij) :=
    inferInstanceAs (SecondCountableTopology
      (Fin (B.size ij.val.val.1) → Fin (B.size ij.val.val.2) → F.Carrier))
  let (ij : Subtype P) : BorelSpace (Block ij) :=
    inferInstanceAs (BorelSpace (Fin (B.size ij.val.val.1) → Fin (B.size ij.val.val.2) → F.Carrier))
  let ν (ij : Subtype P) := B.radicalBlockEntryMeasure F.Carrier μ ij.val
  let f (ij : Subtype P) (X : Block ij) :=
    ((m ij.val.val.1)⁻¹).val * X * (m ij.val.val.2).val
  change (Measure.pi ν).map (fun X ij => f ij (X ij)) = _
  have hf (ij : Subtype P) : Measurable (f ij) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hscale (ij : Subtype P) : (ν ij).map (f ij) =
      (orderedBlockModulus T B m ij.val.val.1 ij.val.val.2 : ℝ≥0) • ν ij := by
    have h := HarmonicAnalysis.padicRectangularHaarScalingStatement p F T
      (B.size ij.val.val.1) (B.size ij.val.val.2) (ν ij)
      ((m ij.val.val.1)⁻¹) ((m ij.val.val.2)⁻¹)
    rw [inv_inv] at h
    have h' : (ν ij).map (f ij) =
        ((↑((orderedBlockModulus T B m⁻¹ ij.val.val.1 ij.val.val.2)⁻¹) : ℝ≥0)) • ν ij := by
      simpa only [orderedBlockModulus, Pi.inv_apply, Units.val_inv_eq_inv_val,
        Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] using h
    rwa [inverse_orderedBlockModulus] at h'
  let (ij : Subtype P) : SigmaFinite ((ν ij).map (f ij)) := by
    rw [hscale]
    infer_instance
  rw [Measure.pi_map_pi (fun ij => (hf ij).aemeasurable)]
  simp_rw [hscale]
  exact HarmonicAnalysis.pi_nnreal_smul _ _

omit [MeasurableSpace F.Carrier] in
private theorem leviAction_radicalPattern_inv
    (P : B.UpperPair → Prop) [DecidablePred P]
    (m : B.Levi F.Carrier) (X : B.RadicalPatternCoordinates F.Carrier P) :
    B.leviAction F.Carrier m⁻¹ (B.radicalPattern F.Carrier P X) =
      B.radicalPattern F.Carrier P
        (fun ij => ((m ij.val.val.1)⁻¹).val * X ij * (m ij.val.val.2).val) := by
  apply (B.radicalCoordinates F.Carrier).injective
  funext ij
  rw [BlockShape.radicalCoordinates_leviAction]
  simp only [BlockShape.radicalPattern, Equiv.apply_symm_apply, Pi.inv_apply, inv_inv]
  by_cases h : P ij <;> simp [h]

/-- Conjugating the forward radical coordinates by the inverse of an embedded Levi
element scales their integral by the inversion modulus. -/
theorem lintegral_forwardRadical_conj (μ : Measure F.Carrier)
    (m : B.Levi F.Carrier) :
    letI := T.topology
    letI : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure]
      (f : GeneralLinear n F.Carrier → ℝ≥0∞), Measurable f →
      ∫⁻ x, f ((B.leviEmbedding F.Carrier m)⁻¹ * forwardRadicalPoint B σ x *
        B.leviEmbedding F.Carrier m) ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) =
        ((forwardInversionModulus T B σ m : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ x, f (forwardRadicalPoint B σ x) ∂(Measure.pi fun _ : InversionCoordinates B σ => μ) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  let : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
  let : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
  intro _ _ f hf
  let A := permutedShape B σ
  let σA : Equiv.Perm (Fin A.length) := σ
  let P (ij : A.UpperPair) : Prop := σA⁻¹ ij.val.2 < σA⁻¹ ij.val.1
  let m' := permutedLeviEquiv B σ m
  let w := weylRepresentative (F := F) B σ
  let L := B.leviEmbedding F.Carrier m
  let L' := A.leviEmbedding F.Carrier m'
  have hL : w * L * w⁻¹ = L' := weylRepresentative_conj_leviEmbedding B σ m
  let ν : Measure (A.RadicalPatternCoordinates F.Carrier P) :=
    Measure.pi fun ij : Subtype P => A.radicalBlockEntryMeasure F.Carrier μ ij.val
  let ξ := Measure.pi fun _ : InversionCoordinates B σ => μ
  let C := A.radicalPatternCurry F.Carrier P
  have hC : MeasurePreserving C ξ ν := A.measurePreserving_radicalPatternCurry F.Carrier P μ
  let (ij : Subtype P) : SecondCountableTopology (A.RadicalBlock F.Carrier ij.val) :=
    inferInstanceAs (SecondCountableTopology
      (Fin (A.size ij.val.val.1) → Fin (A.size ij.val.val.2) → F.Carrier))
  let (ij : Subtype P) : BorelSpace (A.RadicalBlock F.Carrier ij.val) :=
    inferInstanceAs (BorelSpace
      (Fin (A.size ij.val.val.1) → Fin (A.size ij.val.val.2) → F.Carrier))
  let : BorelSpace (A.RadicalPatternCoordinates F.Carrier P) := Pi.borelSpace
  let coord (X : A.RadicalPatternCoordinates F.Carrier P) :
      A.RadicalPatternCoordinates F.Carrier P := fun ij =>
    ((m' ij.val.val.1)⁻¹).val * X ij * (m' ij.val.val.2).val
  let point (X : A.RadicalPatternCoordinates F.Carrier P) :=
    w⁻¹ * (A.radicalPattern F.Carrier P X).val.val * w
  have hpoint : Continuous point :=
    (continuous_const.mul (continuous_subtype_val.comp (continuous_subtype_val.comp
      (A.continuous_radicalPattern F.Carrier P)))).mul continuous_const
  have hpt (x : InversionCoordinates B σ → F.Carrier) :
      forwardRadicalPoint B σ x = point (C x) :=
    congrArg (fun z : GeneralLinear n F.Carrier => w⁻¹ * z * w)
      (scalarRadicalPattern_eq_radicalPattern (F := F) A P x)
  have hcoord : Measurable coord := by
    exact measurable_pi_iff.mpr fun ij =>
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable.comp
        (measurable_pi_apply ij)
  have hmul (X : A.RadicalPatternCoordinates F.Carrier P) :
      L⁻¹ * point X * L = point (coord X) := by
    have h := leviAction_radicalPattern_inv A P m' X
    have hv := congrArg (fun z : A.unipotentRadical F.Carrier => z.val.val) h
    simp only [map_inv] at hv
    change L⁻¹ * (w⁻¹ * (A.radicalPattern F.Carrier P X).val.val * w) * L =
      w⁻¹ * (A.radicalPattern F.Carrier P (coord X)).val.val * w
    rw [← hv]
    change _ = w⁻¹ * (L'⁻¹ * _ * L') * w
    rw [← hL]
    group
  have hscale : ν.map coord = (forwardInversionModulus T B σ m : ℝ≥0) • ν := by
    rw [forwardInversionModulus, Units.coe_prod]
    exact productBlockMeasure_map_inverseAction T A P μ m'
  change (∫⁻ x, f (L⁻¹ * forwardRadicalPoint B σ x * L) ∂ξ) =
    _ * (∫⁻ x, f (forwardRadicalPoint B σ x) ∂ξ)
  simp only [hpt, hmul]
  have hfp : Measurable (fun X => f (point X)) := hf.comp hpoint.measurable
  calc
    (∫⁻ x, f (point (coord (C x))) ∂ξ) =
        ∫⁻ X, f (point (coord X)) ∂ν := hC.lintegral_comp (hfp.comp hcoord)
    _ = ∫⁻ X, f (point X) ∂(ν.map coord) := (lintegral_map hfp hcoord).symm
    _ = (forwardInversionModulus T B σ m : ℝ≥0) *
        ∫⁻ X, f (point X) ∂ν := by rw [hscale, lintegral_smul_measure]; rfl
    _ = _ := congrArg _ (hC.lintegral_comp hfp).symm

/-- Inverse Levi conjugation on the target radical scales its integral by the
pulled-back target modulus. The equality allows any nonnegative extended scale. -/
theorem lintegral_targetRadical_conj (μ : Measure F.Carrier) (d : ℝ≥0∞)
    (m : B.leviSubgroup F.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
    letI : MeasurableSpace (targetRadical F B σ) := borel _
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure]
      (f : GeneralLinear n F.Carrier → ℝ≥0∞), Measurable f →
      ∫⁻ u : targetRadical F B σ, f ((m : GeneralLinear n F.Carrier)⁻¹ * u * m)
          ∂(targetRadicalMeasure B σ μ d) =
        ((targetLeviModulus T B σ m : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ u : targetRadical F B σ, f u ∂(targetRadicalMeasure B σ μ d) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  let A := permutedShape B σ
  let : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
  let : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
  let : MeasurableSpace (targetRadical F B σ) := borel _
  let : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
  let : MeasurableSpace (A.unipotentRadical F.Carrier) := borel _
  let : BorelSpace (A.unipotentRadical F.Carrier) := ⟨rfl⟩
  intro _ _ f hf
  let w := weylRepresentative (F := F) B σ
  let L : GeneralLinear n F.Carrier := m
  let m₀ := (B.leviEquiv F.Carrier).symm m
  let m' := permutedLeviEquiv B σ m₀
  have hm₀ : B.leviEmbedding F.Carrier m₀ = L := congrArg Subtype.val
    ((B.leviEquiv F.Carrier).apply_symm_apply m)
  have hL : w * L * w⁻¹ = A.leviEmbedding F.Carrier m' :=
    hm₀ ▸ weylRepresentative_conj_leviEmbedding B σ m₀
  let ν := A.radicalBlockEntryMeasure F.Carrier μ
  let (ij : A.UpperPair) : SigmaFinite (ν ij) :=
    inferInstanceAs (SigmaFinite (A.radicalBlockEntryMeasure F.Carrier μ ij))
  let (ij : A.UpperPair) : (ν ij).IsAddHaarMeasure :=
    inferInstanceAs ((A.radicalBlockEntryMeasure F.Carrier μ ij).IsAddHaarMeasure)
  let ρ := A.radicalEntryMeasure F.Carrier μ
  let : ρ.IsHaarMeasure := A.radicalCoordinateMeasure_isHaar F.Carrier ν
  let act := A.leviAction F.Carrier m'⁻¹
  let χ : ℝ≥0∞ := (targetLeviModulus T B σ m : ℝ≥0)
  have hρ : ρ.map act = χ • ρ := by
    have h := glBlockModulusHaar p F T n A ρ m'⁻¹
    rw [(T.leviModulus A).map_inv, Units.val_inv_eq_inv_val, inv_inv] at h
    exact h
  let e (u : A.unipotentRadical F.Carrier) := w⁻¹ * u.val.val * w
  let c (x : GeneralLinear n F.Carrier) := L⁻¹ * x * L
  have he : Measurable e := ((continuous_const.mul
    (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const).measurable
  have hc : Measurable c := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have ha : Measurable act :=
    ((A.continuous_leviAction F.Carrier).comp (continuous_const.prodMk continuous_id)).measurable
  have hce : c ∘ e = e ∘ act := by
    funext u
    change L⁻¹ * (w⁻¹ * u.val.val * w) * L =
      w⁻¹ * ((A.leviEmbedding F.Carrier m')⁻¹ * u.val.val *
        A.leviEmbedding F.Carrier m') * w
    rw [← hL]
    group
  let ρ' := targetRadicalMeasure B σ μ d
  let v : targetRadical F B σ → GeneralLinear n F.Carrier := Subtype.val
  have hv : Measurable v := continuous_subtype_val.measurable
  have hmap : ρ'.map v = d • ρ.map e := by
    have h := A.map_conjugatedRadicalMeasure_val F.Carrier w⁻¹ (targetRadical F B σ) rfl μ d
    rw [inv_inv] at h
    exact h
  have hscale : (ρ'.map v).map c = χ • ρ'.map v := by
    rw [hmap, Measure.map_smul d hc.aemeasurable, Measure.map_map hc he, hce,
      ← Measure.map_map he ha, hρ, Measure.map_smul χ he.aemeasurable,
      smul_smul, smul_smul, mul_comm d]
  change (∫⁻ u, f (c (v u)) ∂ρ') = χ * ∫⁻ u, f (v u) ∂ρ'
  calc
    (∫⁻ u, f (c (v u)) ∂ρ') = ∫⁻ x, f (c x) ∂(ρ'.map v) :=
      (lintegral_map (hf.comp hc) hv).symm
    _ = ∫⁻ x, f x ∂((ρ'.map v).map c) := (lintegral_map hf hc).symm
    _ = χ * ∫⁻ x, f x ∂(ρ'.map v) := by
      rw [hscale, lintegral_smul_measure, smul_eq_mul]
    _ = _ := congrArg _ (lintegral_map hf hv)

end Langlands.NormalizedIntertwining
