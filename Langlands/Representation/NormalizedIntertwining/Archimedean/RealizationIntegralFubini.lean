import Langlands.Analysis.FiniteDimensionalInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealizationInversionTranslation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionIntegralSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceIntegralMajorant

/-! # Compact weighted tests of the inversion integral -/

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open FiniteVectors

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R
local notation "C" => permutedShape B σ
local notation "Y" => (InversionCoordinates B σ → F)
local notation "xg" x:max g:max => (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g

private theorem lintegral_inversionRadical_inv_leviConj (μ : Measure F) [μ.IsAddHaarMeasure]
    (m : (permutedShape B σ).Levi F) (φ : GL N F → ℝ≥0∞) (hφ : Continuous φ) :
    let L := (permutedShape B σ).leviEmbedding F m
    (∫⁻ x : Y, φ (L⁻¹ * inversionRadical F B σ x * L) ∂(Measure.pi fun _ => μ)) =
      (inversionConjugationFactor B σ m : ℝ≥0∞) *
        ∫⁻ x : Y, φ (inversionRadical F B σ x) ∂(Measure.pi fun _ => μ) := by
  have : ProperSpace F := FiniteDimensional.proper_rclike F F
  let shape := permutedShape B σ
  let P (ij : shape.UpperPair) : Prop := σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1
  let L := shape.leviEmbedding F m
  let V := shape.RadicalPatternCoordinates F P
  let e := shape.radicalPatternCurry F P
  let ξ := Measure.pi fun _ : InversionCoordinates B σ => μ
  let νBlock (ij : InvertedPair B σ) := shape.radicalBlockEntryMeasure F μ ij.val
  let ν : Measure V := Measure.pi νBlock
  let point (X : V) : GL N F := (shape.radicalPattern F P X).val.val
  let f (ij : InvertedPair B σ) (X : shape.RadicalBlock F ij.val) :=
    ((m ij.val.val.1)⁻¹).val * X * (m ij.val.val.2).val
  let coord (X : V) : V := fun ij => f ij (X ij)
  let (ij : InvertedPair B σ) : BorelSpace (shape.RadicalBlock F ij.val) :=
    inferInstanceAs (BorelSpace (Fin (shape.size ij.val.val.1) → Fin (shape.size ij.val.val.2) → F))
  let (ij : InvertedPair B σ) : SecondCountableTopology (shape.RadicalBlock F ij.val) :=
    inferInstanceAs (SecondCountableTopology
      (Fin (shape.size ij.val.val.1) → Fin (shape.size ij.val.val.2) → F))
  let : OpensMeasurableSpace V :=
    inferInstanceAs (OpensMeasurableSpace ((ij : InvertedPair B σ) → shape.RadicalBlock F ij.val))
  have he : MeasurePreserving e ξ ν := shape.measurePreserving_radicalPatternCurry F P μ
  have hpt (x : Y) : inversionRadical F B σ x = point (e x) := by
    change shape.radicalMatrix F _ = shape.radicalMatrix F _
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
      ((normalizedDeterminantAbs F _ (m ij.val.val.1) : ℝ≥0) ^ shape.size ij.val.val.2 /
        (normalizedDeterminantAbs F _ (m ij.val.val.2) : ℝ≥0) ^ shape.size ij.val.val.1) • νBlock ij :=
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
    have h : shape.leviAction F m⁻¹ (shape.radicalPattern F P X) = shape.radicalPattern F P (coord X) := by
      apply (shape.radicalCoordinates F).injective
      funext ij
      rw [BlockShape.radicalCoordinates_leviAction]
      simp only [BlockShape.radicalPattern, Equiv.apply_symm_apply, Pi.inv_apply, inv_inv]
      by_cases hij : P ij <;> simp [hij, coord, f]
    have heq := congrArg (fun z : shape.unipotentRadical F => z.val.val) h
    change shape.leviEmbedding F m⁻¹ * point X * (shape.leviEmbedding F m⁻¹)⁻¹ = point (coord X) at heq
    simpa only [L, map_inv, inv_inv] using heq
  have hp : Continuous (φ ∘ point) := hφ.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp (shape.continuous_radicalPattern F P)))
  change (∫⁻ x, φ (L⁻¹ * inversionRadical F B σ x * L) ∂ξ) = _
  simp only [hpt, hconj]
  calc
    (∫⁻ x, φ (point (coord (e x))) ∂ξ) = ∫⁻ X, (φ ∘ point) (coord X) ∂ν :=
      (he.lintegral_map_equiv (fun X => φ (point (coord X))) e).symm
    _ = ∫⁻ X, (φ ∘ point) X ∂(ν.map coord) := (lintegral_map hp.measurable hcoord).symm
    _ = (inversionConjugationFactor B σ m : ℝ≥0∞) * ∫⁻ X, (φ ∘ point) X ∂ν := by
      rw [hν, lintegral_smul_measure]
      rfl
    _ = _ := congrArg (fun t => (inversionConjugationFactor B σ m : ℝ≥0∞) * t)
      (he.lintegral_map_equiv (φ ∘ point) e)

/-- The inversion integrand at a target Levi translate, normalized by the target inducing
character. The Levi argument is written in the source block order. -/
def normalizedInversionIntegrand (s : Fin B.length → ℂ) (H : GL N F → ℂ)
    (g : GL N F) (m : B.Levi F) (x : Y) : ℂ :=
  let m' := reindexLevi B σ m
  (inducingCharacter C (permutedParameter σ s) m')⁻¹ *
    H (xg x ((permutedShape B σ).leviEmbedding F m' * g))

private theorem lintegral_enorm_inversionSlice (μ : Measure F) [μ.IsAddHaarMeasure]
    (s : Fin B.length → ℂ) {H : GL N F → ℂ} (hH : Continuous H)
    (g : GL N F) (m : B.Levi F) (a : ℂ) :
    (∫⁻ x : Y, ‖a * slice B s H (xg x g) m‖ₑ ∂(Measure.pi fun _ => μ)) =
      ∫⁻ x : Y, ‖a * normalizedInversionIntegrand (σ := σ) s H g m x‖ₑ
        ∂(Measure.pi fun _ => μ) := by
  let m' := reindexLevi B σ m
  let w := weylRepresentative F B σ
  let L := B.leviEmbedding F m
  let L' := (permutedShape B σ).leviEmbedding F m'
  let d := inversionConjugationFactor B σ m'
  let dc : ℂ := (d : ℝ)
  let c := inducingCharacter C (permutedParameter σ s) m'
  let φ (n : GL N F) := a * (c⁻¹ * H (L * (w⁻¹ * n * g)))
  have hφ : Continuous φ := continuous_const.mul (continuous_const.mul
    (hH.comp (continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const))))
  have hconj : w * L * w⁻¹ = L' := weylRepresentative_reindexLevi B σ m
  have he (n : GL N F) : L * (w⁻¹ * (L'⁻¹ * n * L') * g) = w⁻¹ * n * (L' * g) := by
    rw [← hconj]
    group
  have hr (x : Y) : a * normalizedInversionIntegrand (σ := σ) s H g m x =
      φ (L'⁻¹ * inversionRadical F B σ x * L') := by
    unfold normalizedInversionIntegrand φ
    rw [he]
  have hchar : c = dc * inducingCharacter B s m := inducingCharacter_permuted_eq B σ s m
  have hc : c ≠ 0 := inducingCharacter_ne_zero (B := C) _ _
  have hd : dc ≠ 0 := fun h => hc (by rw [hchar, h, zero_mul])
  have hl (x : Y) : a * slice B s H (xg x g) m = dc * φ (inversionRadical F B σ x) := by
    change a * ((inducingCharacter B s m)⁻¹ * H _) = dc * (a * (c⁻¹ * H _))
    rw [hchar]
    field_simp [hd, inducingCharacter_ne_zero s m]
    rfl
  have hdc : ‖dc‖ₑ = (d : ℝ≥0∞) := by
    simp [dc, enorm_eq_nnnorm, Complex.nnnorm_real]
  simp_rw [hl, hr, enorm_mul dc, hdc]
  rw [lintegral_inversionRadical_inv_leviConj μ m' (fun n => ‖φ n‖ₑ) (continuous_enorm.comp hφ)]
  exact lintegral_const_mul (d : ℝ≥0∞) (f := fun x => ‖φ (inversionRadical F B σ x)‖ₑ)
    ((continuous_enorm.comp hφ).comp (continuous_inversionRadical B σ)).measurable

omit [MeasurableSpace F] [BorelSpace F] in
/-- Joint continuity of the normalized inversion integrands in a continuous family of
Levi arguments. -/
theorem continuous_normalizedInversionIntegrand {X : Type} [TopologicalSpace X]
    (s : Fin B.length → ℂ) {H : GL N F → ℂ} (hH : Continuous H)
    (g : GL N F) {t : X → B.Levi F} (ht : Continuous t) :
    Continuous fun p : Y × X => normalizedInversionIntegrand (σ := σ) s H g (t p.2) p.1 := by
  let shape := permutedShape B σ
  let s' := permutedParameter σ s
  let m (q : X) := reindexLevi B σ (t q)
  have hm : Continuous m := continuous_pi fun i =>
    (continuous_apply (σ⁻¹ i)).comp ht
  have hχ : Continuous (inducingCharacter shape s' : shape.Levi F → ℂ) := by
    rw [LeviTensor.inducingCharacter_eq_prodFun]
    exact continuous_finsetProd _ fun i _ =>
      (LeviTensor.contMDiff_detCharacter (F := F) _ _).continuous.comp (continuous_apply i)
  have he : Continuous fun p : Y × X => shape.leviEmbedding F (m p.2) * g :=
    (((shape.leviEmbeddingContinuous F).continuous.comp hm).comp continuous_snd).mul
      continuous_const
  exact ((hχ.comp (hm.comp continuous_snd)).inv₀ (fun p => inducingCharacter_ne_zero s' (m p.2))).mul
    (hH.comp ((continuous_const.mul ((continuous_inversionRadical B σ).comp continuous_fst)).mul he))

omit [BorelSpace F] in
/-- Integrating a normalized inversion integrand recovers the target slice of the
inversion integral. -/
theorem integral_normalizedInversionIntegrand (μ : Measure F)
    (s : Fin B.length → ℂ) (H : GL N F → ℂ) (g : GL N F) (m : B.Levi F) :
    (∫ x : Y, normalizedInversionIntegrand (σ := σ) s H g m x ∂(Measure.pi fun _ => μ)) =
      slice C (permutedParameter σ s) (inversionIntegral B σ μ H) g (reindexLevi B σ m) := by
  unfold normalizedInversionIntegrand
  rw [integral_const_mul]
  rfl

/-- Under a common integrable bound for the normalized target integrands, a compact
weighted test of the integral can be computed by testing the source slices inside the
inversion integral. -/
theorem integral_inversionSlice_compact_exchange (μ : Measure F) [μ.IsAddHaarMeasure]
    {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (s : Fin B.length → ℂ) {H : GL N F → ℂ} (hH : Continuous H) (g : GL N F)
    {t : X → B.Levi F} (ht : Continuous t) {w : X → ℂ} (hw : Continuous w)
    {M : Y → ℝ} (hM : Integrable M (Measure.pi fun _ => μ))
    (hb : ∀ q x, ‖normalizedInversionIntegrand (σ := σ) s H g (t q) x‖ ≤ M x) :
    Integrable (fun x : Y => ∫ q, w q * slice B s H (xg x g) (t q) ∂ν)
        (Measure.pi fun _ => μ) ∧
      (∫ q, w q * slice C (permutedParameter σ s) (inversionIntegral B σ μ H) g
          (reindexLevi B σ (t q)) ∂ν) =
        ∫ x : Y, ∫ q, w q * slice B s H (xg x g) (t q) ∂ν ∂(Measure.pi fun _ => μ) := by
  have : ProperSpace F := FiniteDimensional.proper_rclike F F
  let ξ := Measure.pi fun _ : InversionCoordinates B σ => μ
  let a (p : Y × X) := w p.2 * slice B s H (xg p.1 g) (t p.2)
  let b (p : Y × X) := w p.2 * normalizedInversionIntegrand (σ := σ) s H g (t p.2) p.1
  have ha : Continuous a :=
    (hw.comp continuous_snd).mul (continuous_inversionSlice s σ hH ht g)
  have hb' : Continuous b :=
    (hw.comp continuous_snd).mul (continuous_normalizedInversionIntegrand s hH g ht)
  obtain ⟨D, hD⟩ := (isCompact_univ.image hw.norm).bddAbove
  have hi : Integrable b (ξ.prod ν) := by
    refine ((hM.const_mul D).comp_fst ν).mono' hb'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have hDp : ‖w p.2‖ ≤ D := hD ⟨p.2, mem_univ _, rfl⟩
    exact (norm_mul _ _).trans_le
      (mul_le_mul hDp (hb p.2 p.1) (norm_nonneg _) ((norm_nonneg _).trans hDp))
  have hj : Integrable a (ξ.prod ν) := by
    refine ⟨ha.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have he : (∫⁻ p, ‖a p‖ₑ ∂(ξ.prod ν)) = ∫⁻ p, ‖b p‖ₑ ∂(ξ.prod ν) := by
      rw [lintegral_prod_symm' _ ha.enorm.measurable, lintegral_prod_symm' _ hb'.enorm.measurable]
      exact lintegral_congr fun q => lintegral_enorm_inversionSlice μ s hH g (t q) (w q)
    exact he.trans_lt (hasFiniteIntegral_iff_enorm.mp hi.2)
  refine ⟨hj.integral_prod_left, ?_⟩
  calc
    _ = ∫ q, w q * (∫ x : Y, slice B s H (xg x g) (t q) ∂ξ) ∂ν := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
        congrArg (w q * ·) (slice_inversionIntegral μ s hH g (t q)))
    _ = ∫ q, ∫ x : Y, a (x, q) ∂ξ ∂ν := by simp_rw [a, integral_const_mul]
    _ = _ := (integral_integral_swap hj).symm

section CompactOrbit

variable {π : Blocks F B} {s : Fin B.length → ℂ}
  {ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}

omit [BorelSpace F] in
private theorem exists_integrable_rightCompact_majorant (μ : Measure F)
    (hρ : IsLeviRealization ρ) (f : inducedKFinite π s)
    (hI : ∀ g : GL N F, Integrable (fun x : Y => transportRealization s ρ f (xg x g))
      (Measure.pi fun _ => μ)) (g : GL N F) :
    ∃ M : Y → ℝ, Integrable M (Measure.pi fun _ => μ) ∧
      ∀ k : K[N,F], ∀ x : Y, ‖transportRealization s ρ f (xg x g * Unitary.toUnits k)‖ ≤ M x := by
  classical
  let : CompactSpace (K[N,F]) := compactSpace_unitaryMatrices
  let T := transportRealization s ρ
  let H := T f
  let R (k : K[N,F]) : GL N F → ℂ := fun h => H (h * Unitary.toUnits k)
  let S := Submodule.span ℂ (Set.range R)
  let E := orbitSpan (inducedRep π s) f
  have : FiniteDimensional ℂ E := kFiniteRep_isFiniteVector _ _ f
  have hS : S ≤ E.map T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    let k' : unitaryCompact F N := ⟨Unitary.toUnits k, k.2⟩
    have hk : compactToUnitary k' = k := Subtype.ext rfl
    exact ⟨inducedRep π s k f, action_mem_orbitSpan _ _ _, funext fun h => by
      rw [← hk]
      exact transportRealization_inducedRep hρ f k' h⟩
  have : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (Submodule.inclusion hS) (Submodule.inclusion_injective hS)
  obtain ⟨d, pts, ℓ, hℓ, hinterp⟩ := Langlands.Analysis.exists_interpolation S
  have hI' (l : GL N F → ℂ) (hl : l ∈ S) :
      Integrable (fun x : Y => l (xg x g)) (Measure.pi fun _ => μ) := by
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨k, rfl⟩ := hl
      simpa only [R, mul_assoc] using hI (g * Unitary.toUnits k)
    | zero => exact integrable_zero _ _ _
    | add l m hl hm il im => exact il.add im
    | smul a l hl il => exact il.smul a
  have hbound (j : Fin d) : ∃ D : ℝ, ∀ k : K[N,F], ‖R k (pts j)‖ ≤ D := by
    have hR : Continuous fun k => R k (pts j) :=
      (contMDiff_transportRealization hρ f).continuous.comp
        (continuous_const.mul continuous_unitary_toUnits)
    obtain ⟨D, hD⟩ := (isCompact_univ.image hR.norm).bddAbove
    exact ⟨D, fun k => hD ⟨k, mem_univ _, rfl⟩⟩
  choose D hD using hbound
  refine ⟨fun x => ∑ j, D j * ‖ℓ j (xg x g)‖,
    integrable_finsetSum _ (fun j _ => (hI' _ (hℓ j)).norm.const_mul (D j)), ?_⟩
  intro k x
  change ‖R k (xg x g)‖ ≤ _
  rw [hinterp _ (Submodule.subset_span (mem_range_self k))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hD j k) (norm_nonneg _)

omit [BorelSpace F] in
/-- The pointwise convergence hypothesis supplies an integrable majorant for the
normalized inversion integrands as the Levi argument varies by a compact right
translate. -/
theorem exists_integrable_normalizedInversion_majorant (μ : Measure F)
    (hρ : IsLeviRealization ρ) (f : inducedKFinite π s)
    (hI : ∀ g : GL N F, Integrable (fun x : Y => transportRealization s ρ f (xg x g))
      (Measure.pi fun _ => μ)) (k : unitaryCompact F N) (m : B.Levi F) :
    ∃ M : Y → ℝ, Integrable M (Measure.pi fun _ => μ) ∧
      ∀ q : LeviUnitary F B, ∀ x : Y,
        ‖normalizedInversionIntegrand (σ := σ) s (transportRealization s ρ f)
          k.val (m * unitaryLevi q) x‖ ≤ M x := by
  let shape := permutedShape B σ
  let L := shape.leviEmbedding F
  let χ : shape.Levi F → ℂ := inducingCharacter shape (permutedParameter σ s)
  let m' := reindexLevi B σ m
  let q' (q : LeviUnitary F B) := reindexLevi B σ (unitaryLevi q)
  obtain ⟨M, hM, hb⟩ := exists_integrable_rightCompact_majorant μ hρ f hI (L m' * k.val)
  refine ⟨fun x => ‖(χ m')⁻¹‖ * M x, hM.const_mul _, ?_⟩
  intro q x
  let u (i : Fin shape.length) : unitaryCompact F (shape.size i) :=
    ⟨Unitary.toUnits (q (σ⁻¹ i)), (q (σ⁻¹ i)).2⟩
  have hu : L (q' q) ∈ unitaryCompact F N := leviEmbedding_mem_unitaryGroup shape u
  let v : unitaryCompact F N := ⟨k.val⁻¹ * L (q' q) * k.val,
    (unitaryCompact F N).mul_mem
      ((unitaryCompact F N).mul_mem ((unitaryCompact F N).inv_mem k.2) hu) k.2⟩
  have hc : χ (q' q) = 1 := Stages.inducingCharacter_of_compact shape _ _ fun i => (u i).2
  have hchar : χ (reindexLevi B σ (m * unitaryLevi q)) = χ m' := by
    rw [map_mul]
    have hmχ : χ (m' * q' q) = χ m' * χ (q' q) :=
      Stages.inducingCharacter_mul shape _ _ _
    change χ (m' * q' q) = χ m'
    rw [hmχ, hc, mul_one]
  have he : L (reindexLevi B σ (m * unitaryLevi q)) * k.val =
      (L m' * k.val) * v.val := by
    rw [map_mul, map_mul]
    change (L m' * L (q' q)) * k.val = (L m' * k.val) * (k.val⁻¹ * L (q' q) * k.val)
    group
  change ‖(χ (reindexLevi B σ (m * unitaryLevi q)))⁻¹ * transportRealization s ρ f
    (xg x (L (reindexLevi B σ (m * unitaryLevi q)) * k.val))‖ ≤ ‖(χ m')⁻¹‖ * M x
  rw [hchar, he, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [toUnits_compactToUnitary, mul_assoc] using hb (compactToUnitary v) x

end CompactOrbit

end Langlands.NormalizedIntertwining.Archimedean
