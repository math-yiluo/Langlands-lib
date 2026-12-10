import Langlands.Representation.RealReductive.Bridge.HarrisExpansionClauseOne
import Langlands.Representation.RealReductive.Bridge.HarrisCompactFamilyOfEmbeddings
import Langlands.Representation.RealReductive.Bridge.BasicLineTrace
import Langlands.Representation.RealReductive.Bridge.BasicCentralExponent
import Langlands.Representation.RealReductive.BasicImaginaryTemperedStatement
import Langlands.Representation.RealReductive.InductionBasicStatement
import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # Basic trace families of the Harris similitude group along a line

A line `s ↦ ν₀ + s α` of continuous parameters of basic data `(P, δ)` of the Harris similitude
group gives a one-dimensional basic trace family, provided the covariant traces of
`π_{δ, ν₀ + s α}` are entire in `s`, the representations at imaginary `s` have central character
`χ⁻¹`, and their parameters are imaginary on the vectors of the split part orthogonal to the
central split Lie algebra. At imaginary `s` the constituents are the tempered summands of
`π_{δ, ν₀ + s α}` (Clozel–Delorme 1990, §5.2), realized as Harris representations. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean (linearRepresentation)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

section Subrepresentation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A representation embedded by an intertwining isometry in a representation with central
character `ω` has central character `ω`. -/
theorem hasCentralCharacter_of_linearIsometry {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (R : RealReductiveGroup 𝔸 G) (ι : V →ₗᵢ[ℂ] W) {π : G →* (V →L[ℂ] V)}
    {π' : G →* (W →L[ℂ] W)} (hι : ∀ g x, ι (π g x) = π' g (ι x))
    (ω : Subgroup.center G →* ℂˣ) (h : HasCentralCharacter R (linearRepresentation π') ω) :
    HasCentralCharacter R (linearRepresentation π) ω := by
  intro z x
  apply ι.injective
  change ι (π z x) = ι ((ω z : ℂ) • x)
  rw [hι, map_smul]
  exact h z (ι x)

end Subrepresentation

end Langlands.RealReductive

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal SimilitudeAmbient

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact R

/-- **Tempered constituents at an imaginary parameter.** Let `(P, δ, ν)` be basic data of the
Harris similitude group with `ν` imaginary on the vectors of the split part orthogonal to the
central split Lie algebra, and let `π_{δ,ν}` have central character `χ⁻¹`. Then `π_{δ,ν}` is
the orthogonal sum of the images of finitely many intertwining isometric embeddings of Harris
representations, which are tempered for every Haar measure of the norm-one group, have
central character `χ⁻¹` and carry a character of the positive scalars; if the constituents
have traces `c k` on a test function, then `π_{δ,ν}` has the trace `∑ k, c k` on the zero
group. -/
theorem exists_temperedConstituents (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁)
    [IsHaarMeasure μ]
    (hS83 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{w, w, h} R)
    (hS52 : InductionBasicStatement.{w, w, h}) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{w, h} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), P.IsBasicData δ ν →
      (∀ H : P.splitPart, (∀ X : (R).lieSplitComponent,
        traceForm (H : SimilitudeAmbient A) (X.val : SimilitudeAmbient A) = 0) → (ν H).re = 0) →
      RealReductive.HasCentralCharacter R
        (linearRepresentation (P.normalizedInduction δ ν).action) χ⁻¹ →
      ∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C)
        (e : ∀ k, (Q k).Space →ₗᵢ[ℂ] (P.normalizedInduction δ ν).Space),
        (∀ k, (Q k).IsTempered μ) ∧
        (∀ k, KottwitzReal.HasCentralCharacter σ (Q k).linearAction χ⁻¹) ∧
        (∀ k, ∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : (Q k).Space),
          (Q k).action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) ∧
        (∀ k (g : G) x, e k ((Q k).action g x) = (P.normalizedInduction δ ν).action g (e k x)) ∧
        (∀ k k', k ≠ k' → ∀ x y, ⟪e k x, e k' y⟫_ℂ = 0) ∧
        (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤ ∧
        ∀ (f : KottwitzReal.TestFunction σ χ) (c : Fin m → ℂ), (∀ k, (Q k).HasTrace μ f.toFun (c k)) →
          HasTraceOn (P.normalizedInduction δ ν).action (R).zeroGroup
            (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)
            f.toFun (∑ k, c k) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  have : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  intro P δ ν hδ hre hcent
  let φ : G₁ ≃ₜ* (R).zeroGroup := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  have hφμ : (Measure.map φ μ).IsHaarMeasure := φ.isHaarMeasure_map μ
  have hR : (R).IsInnerType :=
    connectedRealPointsInnerType _ _ _ (harrisSimilitudeConnectedRealPoints D C)
  obtain ⟨Cb, hCb⟩ := (hS52 _ _ R P hR).2.2 δ hδ.isUnitary hδ.isIrreducible
  have hadmπ : Archimedean.IsAdmissible (P.normalizedInduction δ ν).action K := (hCb ν).1
  have h83 := hS83 (harrisSimilitudeConnectedRealPoints D C) P δ ν hδ hre
  dsimp only at h83
  obtain ⟨-, -, ωZ, m, τ, ι, -, hτ, horth, hspan, -, htrτ⟩ := h83
  have hadm : ∀ k, Archimedean.IsAdmissible (τ k).action K := fun k =>
    isAdmissible_of_linearIsometry (ι k) (hτ k).2.2.2 hadmπ
  have hsep : ∀ k, TopologicalSpace.SeparableSpace (τ k).Space := fun k => by
    have := RealReductiveGroup.secondCountableTopology R
    exact separableSpace_of_isTopologicallyIrreducible (τ k).continuous_action (hτ k).1
  have hcentτ : ∀ k, RealReductive.HasCentralCharacter R
      (linearRepresentation (τ k).action) χ⁻¹ := fun k =>
    hasCentralCharacter_of_linearIsometry R (ι k) (hτ k).2.2.2 χ⁻¹ hcent
  choose Q e he htrace htemp hcentQ hψ using fun k =>
    exists_realRepresentation_of_tempered.{u,v,w,h,max w h} D C (τ k) (hsep k) (hτ k).1
      (hadm k) (hτ k).2.1 (hcentτ k)
  have he' : ∀ k g x, (e k).symm ((Q k).action g x) = (τ k).action g ((e k).symm x) :=
    fun k => symm_intertwining_of_linearIsometryEquiv (e k) (he k)
  refine ⟨m, Q, fun k => (ι k).comp (e k).symm.toLinearIsometry,
    fun k => htemp k μ inferInstance, hcentQ, hψ, fun k g x => ?_, fun k k' hkk' x y => ?_, ?_,
    fun f c hc => ?_⟩
  · change ι k ((e k).symm ((Q k).action g x)) = _
    rw [he', (hτ k).2.2.2]
    rfl
  · exact horth k k' hkk' _ _
  · rw [← hspan]
    congr 1
    funext k
    exact LinearMap.range_comp_of_range_eq_top _ (e k).symm.toLinearEquiv.range
  · obtain ⟨ti, hti, hsum⟩ := htrτ (splitCharacterOfCenter D C χ) (Measure.map φ μ) hφμ
      (harrisSimilitudeTestFunction D C f)
    have hc' : ∀ k, ti k = c k := fun k =>
      HasTraceOn.unique (hti k) ((htrace k μ f.toFun (c k)).mp (hc k))
    have hti' : ti = c := funext hc'
    rw [hti'] at hsum
    exact hsum

/-- **A basic trace family along a line.** Let `(P, δ, ν₀)` be basic data of the Harris
similitude group and `α` a direction such that, for real `t`, the parameter `ν₀ + (t i) α` is
imaginary on the vectors of the split part orthogonal to the central split Lie algebra and
`π_{δ, ν₀ + (t i) α}` has central character `χ⁻¹`, and such that the trace of every test
function on `π_{δ, ν₀ + s α}` is entire in `s`. Then there is a one-dimensional basic trace
family whose trace at `s` is the trace on `π_{δ, ν₀ + s α}` and whose constituents at `t` are
realized by intertwining isometric embeddings with orthogonal images spanning
`π_{δ, ν₀ + (t i) α}`. The sums of the finite parts of the constituents at `t` and at `0` are
equivalent under `K∞`: all `π_{δ, ν₀ + (t i) α}` act on one space, by the same operators on
`K`. -/
theorem exists_basicTraceFamily_of_line (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁)
    [IsHaarMeasure μ]
    (hS83 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{w, w, h} R)
    (hS52 : InductionBasicStatement.{w, w, h}) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{w, h} P.zeroLeviSubgroup)
      (ν₀ α : P.ComplexDual), P.IsBasicData δ ν₀ →
      (∀ (t : ℝ) (H : P.splitPart), (∀ X : (R).lieSplitComponent,
        traceForm (H : SimilitudeAmbient A) (X.val : SimilitudeAmbient A) = 0) →
        ((ν₀ + ((t : ℂ) * Complex.I) • α) H).re = 0) →
      (∀ t : ℝ, RealReductive.HasCentralCharacter R
        (linearRepresentation (P.normalizedInduction δ (ν₀ + ((t : ℂ) * Complex.I) • α)).action)
        χ⁻¹) →
      (∀ f : KottwitzReal.TestFunction σ χ, ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ s : ℂ,
        HasTraceOn (P.normalizedInduction δ (ν₀ + s • α)).action (R).zeroGroup
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)
          f.toFun (T s)) →
      ∃ B : BasicTraceFamily.{u,v,w,h} D C χ μ, B.dim = 1 ∧
        (∀ (f : KottwitzReal.TestFunction σ χ) (s : Fin B.dim → ℂ),
          HasTraceOn (P.normalizedInduction δ (ν₀ + (∑ i, s i) • α)).action (R).zeroGroup
            (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)
            f.toFun (B.trace f s)) ∧
        (∀ t : Fin B.dim → ℝ,
          ∃ e : ∀ k, (B.constituent t k).Space →ₗᵢ[ℂ]
              (P.normalizedInduction δ (ν₀ + (((∑ i, t i : ℝ) : ℂ) * Complex.I) • α)).Space,
            (∀ k (g : G) x, e k ((B.constituent t k).action g x) =
              (P.normalizedInduction δ (ν₀ + (((∑ i, t i : ℝ) : ℂ) * Complex.I) • α)).action g
                (e k x)) ∧
            (∀ k k', k ≠ k' → ∀ x y, ⟪e k x, e k' y⟫_ℂ = 0) ∧
            (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤) ∧
        ∀ t : Fin B.dim → ℝ,
          HarrisCompactFamilyEquivalent D C (B.constituent t) (B.constituent 0) := by
  let : Module.Finite ℚ A := D.finite_rat
  intro P δ ν₀ α hδ hre hcent htr
  have hR : (R).IsInnerType :=
    connectedRealPointsInnerType _ _ _ (harrisSimilitudeConnectedRealPoints D C)
  obtain ⟨Cb, hCb⟩ := (hS52 _ _ R P hR).2.2 δ hδ.isUnitary hδ.isIrreducible
  choose m Q e htemp hcentQ _hψ he horth hspan htrace using fun t : ℝ =>
    exists_temperedConstituents.{u,v,w,h} D C χ μ hS83 hS52 P δ
      (ν₀ + ((t : ℂ) * Complex.I) • α) hδ (hre t) (hcent t)
  choose T hT hTtr using htr
  have hsum : ∀ t : Fin 1 → ℝ,
      (∑ i, (t i : ℂ) * Complex.I) = ((∑ i, t i : ℝ) : ℂ) * Complex.I := fun t => by
    push_cast
    rw [Finset.sum_mul]
  refine ⟨{ dim := 1
            dim_pos := Nat.one_pos
            trace := fun f s => T f (∑ i, s i)
            differentiable_trace := fun f _ => (hT f).comp (by fun_prop)
            length := fun t => m (∑ i, t i)
            constituent := fun t => Q (∑ i, t i)
            isTempered_constituent := fun t => htemp (∑ i, t i)
            hasCentralCharacter_constituent := fun t => hcentQ (∑ i, t i)
            trace_imaginary := fun f _ t c hc => ?_ }, rfl, fun f s => hTtr f _,
    fun t => ⟨e (∑ i, t i), he _, horth _, hspan _⟩, fun t =>
      harrisCompactFamilyEquivalent_of_orthogonalEmbeddings D C _ _ (hcentQ _) (hcentQ _)
        (e _) (he _) (horth _) (hspan _) (e _) (he _) (horth _) (hspan _)
        (P.normalizedInductionParameterEquiv δ _ _).toLinearEquiv
        (fun k x => P.normalizedInductionParameterEquiv_action_compact δ _ _ k x)
        ((hCb _).1) ((hCb _).1)⟩
  change T f (∑ i, (t i : ℂ) * Complex.I) = _
  rw [hsum t]
  exact HasTraceOn.unique (hTtr f _) (htrace _ f c hc)

end Langlands.RealReductive.Bridge
