import Langlands.Representation.RealReductive.PseudoCoefficientStatement
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.TemperedEmbeddingStatement
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeGroupProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeFunctionProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeDiscreteSeriesProof
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeConnectedRealPointsProof
import Langlands.Shimura.PEL.HarrisPseudoCoefficientTraceIsolation
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence

/-!
# Pseudo-coefficients on the Harris similitude group from the real reductive theory

`PseudoCoefficientStatement` for `harrisSimilitude D C` and `TemperedEmbeddingStatement`
imply `HarrisDiscreteSeriesPseudoCoefficientStatement D C`, hence
`HarrisDiscreteSeriesTraceIsolationStatement D C` (Clozel–Delorme 1990, §5.2, Corollaire,
printed p. 213). The pseudo-coefficient `f₀` of `PseudoCoefficientStatement` for the
restriction `χ|_A` of the central character is a Harris test function covariant by `χ`
(`kottwitzTestFunctionOfReal`), left `K_∞`-finite because `K_∞ = A · (K_∞ ∩ K)`
(`isLeftCompactFinite_of_isBiFinite`). Its traces are compared through the norm-one slice
`normOne σ = ⁰G`. On a tempered representation `P` inequivalent to `P₀`, the second part of
`TemperedEmbeddingStatement` presents `P` as a normalized induction from basic data, on which
the trace of `f₀` vanishes; `HilbertRepresentation.IsEquivalent.hasTraceOn` carries the trace
back to `P`.
-/

noncomputable section

open MeasureTheory
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open Langlands.Analysis.OperatorIdeals
open Langlands.Shimura.ClozelRealPlace (IsBiFinite)

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

universe v w w'

/-- The integrated trace on a subgroup is transported along a bounded equivalence of Hilbert
representations, by rectangular trace cyclicity. -/
theorem HilbertRepresentation.IsEquivalent.hasTraceOn {G : Type v} [Group G] [TopologicalSpace G]
    {π : HilbertRepresentation.{v, w} G} {π' : HilbertRepresentation.{v, w'} G}
    (hππ' : π.IsEquivalent π') (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) (f : G → ℂ) (c : ℂ) (h : HasTraceOn π'.action H μ f c) :
    HasTraceOn π.action H μ f c := by
  obtain ⟨e, he⟩ := hππ'
  obtain ⟨T, hT, hc, hx⟩ := h
  let B := e.symm.toContinuousLinearMap
  let C' := e.toContinuousLinearMap
  have hCB : C'.comp B = ContinuousLinearMap.id ℂ π'.Space :=
    ContinuousLinearMap.ext e.apply_symm_apply
  obtain ⟨hclass, _, hcyc⟩ := operatorTraceCyclicity π'.Space π.Space T B C' hT
  refine ⟨(B.comp T).comp C', hclass, ?_, ?_⟩
  · simpa only [hCB, ContinuousLinearMap.comp_id, hc] using hcyc
  · intro x
    have hfun (g : H) : B (f g • π'.action g (e x)) = f g • π.action g x := by
      rw [map_smul]
      congr 1
      change e.symm (π'.action g (e x)) = π.action g x
      rw [← he, e.symm_apply_apply]
    refine ⟨(B.integrable_comp (hx (e x)).1).congr (Filter.Eventually.of_forall hfun), ?_⟩
    change e.symm (T (e x)) = _
    rw [(hx (e x)).2]
    change B (∫ g : H, f g • π'.action g (e x) ∂μ) = _
    simpa only [hfun] using (B.integral_comp_comm (hx (e x)).1).symm

end Langlands.RealReductive

namespace Langlands.RealReductive.Bridge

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
local notation "K∞" => D.archimedeanCentralizer C

/-- The restriction of a character of the centre of `G` to the split component. -/
abbrev harrisSplitCharacter (χ : Subgroup.center G →* ℂˣ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).splitComponent →* ℂˣ :=
  letI : Module.Finite ℚ A := D.finite_rat
  χ.comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C))

/-- The restriction of a character of the centre of `G` to the positive real scalars. -/
def harrisPositiveScalarCharacter (χ : Subgroup.center G →* ℂˣ) : positiveRealScalars →* ℂˣ :=
  MonoidHom.mk' (fun a => χ (scalarCentral σ a.1)) fun a b => by
    rw [← map_mul]
    exact congrArg χ (Subtype.ext (map_mul (scalarPoint σ) a.1 b.1))

/-- A function in `C_c^∞(G, χ|_A)` for the real reductive realization is a Harris test
function covariant by `χ`. -/
def kottwitzTestFunctionOfReal {χ : Subgroup.center G →* ℂˣ} (f : G → ℂ)
    (hf : letI : Module.Finite ℚ A := D.finite_rat
      f ∈ TestFunction (harrisSimilitude D C) (harrisSplitCharacter D C χ)) :
    KottwitzReal.TestFunction σ χ := by
  letI : Module.Finite ℚ A := D.finite_rat
  obtain ⟨hs, hc, hχ⟩ := (mem_testFunction (harrisSimilitude D C)).mp hf
  refine ⟨f, harrisSimilitudeFunctionBridge D C f hs, ?_, ?_⟩
  · exact hc.comp_homeomorph
      (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)).toHomeomorph
  · intro r g
    have ha : scalarPoint σ r.1 ∈ (harrisSimilitude D C).splitComponent :=
      (mem_harrisSimilitude_splitComponent D C).mpr ⟨r, rfl⟩
    exact hχ ⟨_, ha⟩ g

@[simp] theorem kottwitzTestFunctionOfReal_toFun {χ : Subgroup.center G →* ℂˣ} (f : G → ℂ)
    (hf : letI : Module.Finite ℚ A := D.finite_rat
      f ∈ TestFunction (harrisSimilitude D C) (harrisSplitCharacter D C χ)) :
    (kottwitzTestFunctionOfReal D C f hf).toFun = f :=
  rfl

/-- A bi-`K`-finite function that transforms by a character of the split component is left
`K_∞`-finite, since `K_∞ = A · (K_∞ ∩ K)`. -/
theorem isLeftCompactFinite_of_isBiFinite {f : G → ℂ}
    (ω : letI : Module.Finite ℚ A := D.finite_rat
      (harrisSimilitude D C).splitComponent →* ℂˣ)
    (hω : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (a : (harrisSimilitude D C).splitComponent) (g : G), f (a * g) = (ω a : ℂ) * f g)
    (hf : letI : Module.Finite ℚ A := D.finite_rat
      IsBiFinite (harrisSimilitude D C).maximalCompact f) :
    IsLeftCompactFinite D C f := by
  let : Module.Finite ℚ A := D.finite_rat
  let K := (harrisSimilitude D C).maximalCompact
  let S := Submodule.span ℂ (Set.range fun k : K × K => fun x : G => f ((k.1 : G) * x * (k.2 : G)))
  have : FiniteDimensional ℂ S := hf
  have hle : FiniteVectors.orbitSpan
      (Langlands.FunctionAction.functionRepresentation K∞ G) f ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change Langlands.FunctionAction.functionRepresentation K∞ G k f ∈ S
    obtain ⟨a, ha, c, hc, hk⟩ := (harrisSimilitudeGroupBridge D C).2.1 _ (inv_mem k.2)
    have hfun : Langlands.FunctionAction.functionRepresentation K∞ G k f =
        (ω ⟨a, ha⟩ : ℂ) • fun x : G => f ((c : G) * x * ((1 : K) : G)) := by
      funext x
      rw [Langlands.FunctionAction.functionRepresentation_apply, Subgroup.smul_def]
      change f (((k : G))⁻¹ * x) = (ω ⟨a, ha⟩ : ℂ) * f (c * x * 1)
      rw [hk, mul_one, mul_assoc]
      exact hω ⟨a, ha⟩ (c * x)
    rw [hfun]
    exact S.smul_mem _ (Submodule.subset_span ⟨(⟨c, hc.2⟩, 1), rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

/-- On a representation with central character `χ⁻¹`, the positive real scalars act by
`harrisPositiveScalarCharacter D χ⁻¹`. -/
theorem action_scalarPoint_of_hasCentralCharacter {χ : Subgroup.center G →* ℂˣ}
    (P : RealRepresentation.{u,v,w,h} D C)
    (hP : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹)
    (r : positiveRealScalars) (x : P.Space) :
    P.action (scalarPoint σ r.val) x = (harrisPositiveScalarCharacter D χ⁻¹ r : ℂ) • x :=
  hP (scalarCentral σ r.1) x

/-- On a representation with central character `χ⁻¹`, the split component acts by
`(χ|_A)⁻¹`. -/
theorem action_splitComponent_of_hasCentralCharacter {χ : Subgroup.center G →* ℂˣ}
    (P : RealRepresentation.{u,v,w,h} D C)
    (hP : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹)
    (a : letI : Module.Finite ℚ A := D.finite_rat; (harrisSimilitude D C).splitComponent)
    (x : P.Space) :
    P.action (a : G) x = (↑((harrisSplitCharacter D C χ a)⁻¹) : ℂ) • x := by
  let : Module.Finite ℚ A := D.finite_rat
  exact hP (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C) a) x

/-- The existence of pseudo-coefficients (`PseudoCoefficientStatement`) for
`harrisSimilitude D C` and the induction presentations of irreducible tempered representations
(`TemperedEmbeddingStatement`) give the pseudo-coefficients on the tempered spectrum of the
Harris similitude group. -/
def HarrisPseudoCoefficientFromRealReductiveStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  PseudoCoefficientStatement.{w, w, h, h} (harrisSimilitude D C) →
    TemperedEmbeddingStatement.{w, w, h} →
    HarrisDiscreteSeriesPseudoCoefficientStatement.{u,v,w,h} D C

/-- The same two statements give trace isolation of essentially discrete-series
representations of the Harris similitude group. -/
def HarrisTraceIsolationFromRealReductiveStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  PseudoCoefficientStatement.{w, w, h, h} (harrisSimilitude D C) →
    TemperedEmbeddingStatement.{w, w, h} →
    HarrisDiscreteSeriesTraceIsolationStatement.{u,v,w,h} D C

/-- Transport the pseudo-coefficient of `harrisSimilitude D C` to the Harris test functions. -/
theorem harrisPseudoCoefficientFromRealReductive :
    HarrisPseudoCoefficientFromRealReductiveStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hPC hTE χ μ hμ P₀ hP₀ hχ
  let R := harrisSimilitude D C
  let e := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  let μ' : Measure R.zeroGroup := Measure.map e μ
  have hμ' : μ'.IsHaarMeasure :=
    isHaarMeasure_map_normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C) μ
  let δ₀ := harrisHilbertRepresentation D C P₀
  have hds : IsDiscreteSeries R δ₀ μ' :=
    (isDiscreteSeries_map_normOneZeroGroupEquiv_iff D C P₀ μ
      (action_scalarPoint_of_hasCentralCharacter D C P₀ hχ)).mpr hP₀
  obtain ⟨f₀, hbi, htr₀, hvan⟩ := hPC (harrisSimilitudeConnectedRealPoints D C) μ' hμ'
    (harrisSplitCharacter D C χ) δ₀ P₀.irreducible hds
    (action_splitComponent_of_hasCentralCharacter D C P₀ hχ)
  let f := kottwitzTestFunctionOfReal D C (χ := χ) f₀.1 f₀.2
  refine ⟨f, isLeftCompactFinite_of_isBiFinite D C (harrisSplitCharacter D C χ)
    ((mem_testFunction R).mp f₀.2).2.2 hbi, ?_⟩
  intro P hPχ hPt
  split_ifs with hPP
  · refine (hPP.hasTrace_iff μ f.toFun 1).mpr ?_
    exact (hasTraceOn_map_normOneZeroGroupEquiv_iff σ (D.realPositiveKottwitzHom C)
      P₀.action μ f₀.1 1).mp htr₀
  · let π := harrisHilbertRepresentation D C P
    have hπt : IsTempered R π μ' :=
      (isTempered_map_normOneZeroGroupEquiv_iff D C P μ
        (action_scalarPoint_of_hasCentralCharacter D C P hPχ)).mpr hPt
    have hπω : HasSplitCharacter R π (harrisSplitCharacter D C χ)⁻¹ := fun a x => by
      rw [MonoidHom.inv_apply]
      exact action_splitComponent_of_hasCentralCharacter D C P hPχ a x
    obtain ⟨-, hbasic⟩ := hTE _ _ R μ' π (harrisSimilitudeConnectedRealPoints D C)
      P.irreducible hπt
    obtain ⟨Q, δ, ν, -, hQ, -, -, eQ, heQ⟩ := hbasic _ hπω
    have hind : ∀ (a : R.splitComponent) (x : (Q.normalizedInduction δ ν).Space),
        (Q.normalizedInduction δ ν).action (a : G) x =
          (↑((harrisSplitCharacter D C χ a)⁻¹) : ℂ) • x := by
      intro a x
      obtain ⟨y, rfl⟩ := eQ.surjective x
      rw [← heQ, ← map_smul]
      exact congrArg eQ (action_splitComponent_of_hasCentralCharacter D C P hPχ a y)
    have hne : ¬ (Q.normalizedInduction δ ν).IsEquivalent δ₀ := by
      rintro ⟨e₂, he₂⟩
      exact hPP ⟨eQ.trans e₂, fun g x => (congrArg e₂ (heQ g x)).trans (he₂ g (eQ x))⟩
    have h0 := hvan Q δ ν hQ.1 hind hne
    have h0' : HasTraceOn π.action R.zeroGroup μ' f₀.1 0 :=
      HilbertRepresentation.IsEquivalent.hasTraceOn ⟨eQ, heQ⟩ R.zeroGroup μ' f₀.1 0 h0
    exact (hasTraceOn_map_normOneZeroGroupEquiv_iff σ (D.realPositiveKottwitzHom C)
      P.action μ f₀.1 0).mp h0'

/-- Trace isolation is the pseudo-coefficient scaled by the prescribed trace
(`harrisTraceIsolationFromPseudoCoefficient`). -/
theorem harrisTraceIsolationFromRealReductive :
    HarrisTraceIsolationFromRealReductiveStatement.{u,v,w,h} D C := fun hPC hTE =>
  harrisTraceIsolationFromPseudoCoefficient D C
    (harrisPseudoCoefficientFromRealReductive D C hPC hTE)

end Langlands.RealReductive.Bridge
