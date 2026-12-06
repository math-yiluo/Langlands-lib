import Langlands.Analysis.Local.QuotientCompactDescent
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisShelstadClusterCompactness
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation

/-! # Compactly supported semisimple descent on the Harris group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Function Langlands.QuotientIntegration Langlands.TraceFormula
open Matrix (diagonal)
open MeasureTheory MeasureTheory.Measure NumberField Set _root_.Topology
open scoped CompactlySupported

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "P" => pointMatrices D C
local notation "Z" γ:max => (sliceCentralizer D γ)
local notation "Q" γ:max => (orbitalQuotient D γ)
local notation "δ" γ:max => (normalized σ γ)
local notation "R" γ₀:max γ:max => ((Z γ).subgroupOf (Z γ₀))

/-- Separation of the reference clusters forces the moving centralizer to be a subgroup of
that of the reference point. -/
theorem sliceCentralizer_le_of_separated_diagonal {γ₀ γ : G} {a d : I → Fin n → ℂ}
    (ha : ∀ τ, P (δ γ₀).val τ = diagonal (a τ))
    (hd : ∀ τ, P (δ γ).val τ = diagonal (d τ))
    (hsep : ∀ τ i j, a τ i ≠ a τ j → d τ i ≠ d τ j) : Z γ ≤ Z γ₀ := by
  intro x hx
  change x ∈ twistedCentralizer (MonoidHom.id G₁) (δ γ) at hx
  change x ∈ twistedCentralizer (MonoidHom.id G₁) (δ γ₀)
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  apply Subtype.ext
  apply pointMatrices_injective D C
  funext τ
  have he := congrArg (fun y : G₁ => P y.val τ) hx
  simp only [Subgroup.coe_mul, pointMatrices_mul_apply, hd] at he
  simp only [Subgroup.coe_mul, pointMatrices_mul_apply, ha]
  exact mul_diagonal_eq_diagonal_mul_iff.mpr fun i j hij =>
    mul_diagonal_eq_diagonal_mul_iff.mp he i j (hsep τ i j hij)

/-- The orbital integrand in the reference centralizer, viewed on the relative left quotient. -/
def relativeSliceOrbitalFunction (γ₀ γ : G) (f : G₁ → ℂ) : LeftQuotient (R γ₀ γ) → ℂ :=
  descend (R γ₀ γ) (fun h => f (h.val⁻¹ * δ γ * h.val)) (fun k h => by
    change f ((k.val.val * h.val)⁻¹ * δ γ * (k.val.val * h.val)) = f (h.val⁻¹ * δ γ * h.val)
    exact congrArg f (twistedConj_left_mul (MonoidHom.id G₁) (δ γ)
      ⟨k.val.val, k.property⟩ h.val))

private def compactConjugationAverage {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure L) [IsFiniteMeasureOnCompacts μ] (b : C_c(L, ℝ)) (f : C_c(L, ℂ)) : C_c(L, ℂ) := by
  let w (y x : L) := b x • f (x⁻¹ * y * x)
  have hw : Continuous (fun p : L × L => w p.1 p.2) :=
    (b.continuous.comp continuous_snd).smul
      (f.continuous.comp ((continuous_snd.inv.mul continuous_fst).mul continuous_snd))
  have hz (y x : L) (hx : x ∉ tsupport b) : w y x = 0 := by
    simp only [w, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  refine ⟨⟨fun y => ∫ x, w y x ∂μ, ?_⟩, ?_⟩
  · exact continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := μ)
      b.hasCompactSupport hw.continuousOn (fun y x _ hx => hz y x hx))
  · let K := (fun p : L × L => p.1 * p.2 * p.1⁻¹) '' (tsupport b ×ˢ tsupport f)
    have hK : IsCompact K := (b.hasCompactSupport.prod f.hasCompactSupport).image
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro y hy
    by_contra hyK
    apply hy
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change w y x = 0
    by_cases hx : x ∈ tsupport b
    · have hnot : x⁻¹ * y * x ∉ tsupport f := by
        intro h
        exact hyK ⟨(x, x⁻¹ * y * x), ⟨hx, h⟩, by dsimp; group⟩
      simp only [w, image_eq_zero_of_notMem_tsupport hnot, smul_zero]
    · exact hz y x hx

/-- A single compactly supported centralizer test computes all semisimple orbital integrals
of a compact diagonal family with separation across the reference clusters. -/
def HarrisShelstadCompactDescentStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (γ₀ : G) (a : I → Fin n → ℂ), IsSemisimple D C γ₀ →
    (∀ τ, P (δ γ₀).val τ = diagonal (a τ)) →
  ∀ (T : Set (I → Fin n → ℂ)), IsCompact T →
    (∀ d ∈ T, ∀ τ i j, a τ i ≠ a τ j → d τ i ≠ d τ j) →
  ∀ (c₀ : ℝ) (O₀ : OrbitalMeasures D C μ γ₀ c₀) (f : C_c(G₁, ℂ)),
    ∃ b : C_c(G₁, ℝ), (∀ g, 0 ≤ b g) ∧
    ∃ W : C_c(G₁, ℂ), (∀ y, W y = ∫ g, b g • f (g⁻¹ * y * g) ∂μ) ∧
    ∀ (d : I → Fin n → ℂ), d ∈ T → ∀ (γ : G), IsSemisimple D C γ →
      (∀ τ, P (δ γ).val τ = diagonal (d τ)) →
    ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
      ∃ hle : Z γ ≤ Z γ₀,
        letI : MeasurableSpace (R γ₀ γ) := borel _
        letI : BorelSpace (R γ₀ γ) := ⟨rfl⟩
        letI : MeasurableSpace (LeftQuotient (R γ₀ γ)) := borel _
        letI : BorelSpace (LeftQuotient (R γ₀ γ)) := ⟨rfl⟩
        ∃ (η : Measure (R γ₀ γ)) (ν : Measure (LeftQuotient (R γ₀ γ))),
          η.IsHaarMeasure ∧ ∃ hr : η.IsMulRightInvariant,
          letI := hr
          Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle) η = O.centralizer ∧
          IsCompatible (R γ₀ γ) O₀.centralizer η ν ∧
          orbitalIntegral (δ γ) O.quotient f = ∫ q, relativeSliceOrbitalFunction D γ₀ γ W q ∂ν

set_option maxHeartbeats 4500000 in
/-- Compactness modulo the reference centralizer supplies a family-independent weight. -/
theorem harrisShelstadCompactDescent : HarrisShelstadCompactDescentStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  intro μ hμ γ₀ a hss ha T hT hsep c₀ O₀ f
  let : μ.IsHaarMeasure := hμ
  let : O₀.centralizer.IsHaarMeasure := O₀.haar
  let : O₀.centralizer.IsMulRightInvariant := O₀.rightInvariant
  let H := Z γ₀
  let hH : IsClosed (H : Set G₁) := isClosed_sliceCentralizer D γ₀
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G₁)
  let : O₀.centralizer.Regular := regular_of_haar_secondCountable O₀.centralizer
  obtain ⟨U, hU, hsupport⟩ := harrisShelstadClusterCompactness D C γ₀ a hss ha
    T hT hsep (tsupport f) f.hasCompactSupport
  obtain ⟨b, hb, hbn⟩ := realQuotientCompactNormalization H hH O₀.centralizer U hU
  let W := compactConjugationAverage μ b f
  refine ⟨b, hb, W, fun _ => rfl, ?_⟩
  intro d hd γ hγ hdiag c O
  let hle := sliceCentralizer_le_of_separated_diagonal D C ha hdiag (hsep d hd)
  refine ⟨hle, ?_⟩
  let J := R γ₀ γ
  let : MeasurableSpace J := borel _
  let : BorelSpace J := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let hZ : IsClosed (Z γ : Set G₁) := isClosed_sliceCentralizer D γ
  let hJ : IsClosed (J : Set H) := hZ.preimage continuous_subtype_val
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set H)
  let : O.centralizer.IsHaarMeasure := O.haar
  let : O.centralizer.IsMulRightInvariant := O.rightInvariant
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle
  let η := O.centralizer.map e.symm
  let heHaar : η.IsHaarMeasure := e.symm.isHaarMeasure_map O.centralizer
  let heRight : η.IsMulRightInvariant := isMulRightInvariant_map e.symm O.centralizer
  let : η.IsHaarMeasure := heHaar
  let : η.IsMulRightInvariant := heRight
  let : η.Regular := regular_of_haar_secondCountable η
  have hη : η.map e = O.centralizer := e.toHomeomorph.toMeasurableEquiv.map_map_symm
  obtain ⟨ν, hν⟩ := compatibleMeasureExists J hJ O₀.centralizer η
  refine ⟨η, ν, heHaar, heRight, hη, hν, ?_⟩
  let j := twistedOrbitFunction (MonoidHom.id G₁) (δ γ) id
  have hj : IsClosedEmbedding j := isClosedEmbedding_twistedOrbitFunction_id
    (MonoidHom.id G₁) continuous_id _
    (by simpa only [twistedConj_apply, MonoidHom.id_apply] using isClosed_normalizedOrbit D C γ hγ)
  let F' : C_c(Q γ, ℂ) :=
    ⟨⟨f ∘ j, f.continuous.comp hj.continuous⟩, f.hasCompactSupport.comp_isClosedEmbedding hj⟩
  have hF' : support F' ⊆ leftQuotientProjection hle ⁻¹' U := by
    intro q hq
    induction q using Quotient.inductionOn with
    | h g =>
      change f (g⁻¹ * δ γ * g) ≠ 0 at hq
      exact hsupport d hd (δ γ) hdiag g (subset_tsupport _ hq)
  have hIntegral := quotientCompactDescent (μG := μ) hle hZ hH hη O.compatible
    O₀.compatible hν U b hbn F' hF'
  have hL : orbitalIntegral (δ γ) O.quotient f = ∫ q, F' q ∂O.quotient := by
    apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g => rfl
  rw [hL, hIntegral]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h h =>
    change (∫ g, b g • f ((h.val * g)⁻¹ * δ γ * (h.val * g)) ∂μ) =
      ∫ g, b g • f (g⁻¹ * (h.val⁻¹ * δ γ * h.val) * g) ∂μ
    simp only [mul_inv_rev, mul_assoc]

end Langlands.Shimura.KottwitzReal
