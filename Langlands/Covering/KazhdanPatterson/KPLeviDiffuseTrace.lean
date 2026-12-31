import Langlands.Covering.KazhdanPatterson.KPLeviInducedTrace
import Langlands.Covering.KazhdanPatterson.KPIntervalTwist

/-! # Uniform Hecke bounds and diffuse traces for induced realizations -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 150000
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Filter NumberField IsDedekindDomain KTheory TraceFormula.RestrictedTensor
open Langlands.Global GlobalClassFieldTheory.Reciprocity Langlands.Unramified Langlands.Correspondence
open Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (projection)
open private localLetter from Langlands.Covering.KazhdanPatterson.KPLeviAdelicAction
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Local
open GeneralLinear
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
local notation "U" => kpLiftOpenSubgroup σ D
local notation "hU" => isCompact_kpLiftOpenSubgroup hD

private def localMass (ϖ : Fˣ) (i : Fin (r+2)) (b : Bool) : ℝ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let μ : Measure σ.Extension := Measure.haar
  let t := kpCoverStandardTest σ μ U hU ϖ i
  exact ∫ g, ‖Character.cornerTestFunction μ U hU (if b then star t else t) g‖ ∂μ

private theorem localLetter_le {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (j : σ.Extension →* G)
    (hi : ∀ g y, ‖π g y‖ = ‖y‖) (hc : letI := D.topology
                                      ∀ y, Continuous fun g => π (j g) y)
    (ϖ : Fˣ) (i : Fin (r+2)) (b : Bool) :
    ‖localLetter hD π j hi hc ϖ i b‖ ≤ localMass hD ϖ i b := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let μ : Measure σ.Extension := Measure.haar
  let t := kpCoverStandardTest σ μ U hU ϖ i
  let f := Character.cornerTestFunction μ U hU (if b then star t else t)
  exact Langlands.Analysis.integratedIsometricAction_norm_le μ (π.comp j) (fun g => hi (j g))
    (fun y => (hc y).aestronglyMeasurable) f (f.integrable μ)
end Local

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  {C : KPTraceCoverData hζ (r+1) c} {V : Finset (Global.FinitePlace K)} (hV : C.IsUniformOutside V)
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool

/-- The L¹ norm of the single-place test for a letter, independent of the
Hilbert space and its adelic action. -/
def IsUniformOutside.letterMass (a : Letter) : ℝ :=
  localMass (C.tameSplit_normalized a.1.val (hV a.1).1) (kpFiniteUniformizer a.1.val) a.2.1 a.2.2

theorem AdelicUnitaryAction.uniformLetters_le {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : C.AdelicUnitaryAction H) (a : Letter) :
    ‖π.uniformLetters hV a‖ ≤ hV.letterMass a :=
  localLetter_le (C.tameSplit_normalized a.1.val (hV a.1).1) π.action (C.twistedEmbedding a.1.val)
    π.isometry (π.localContinuous a.1.val (hV a.1).1) (kpFiniteUniformizer a.1.val) a.2.1 a.2.2

variable {J : Type} [Countable J] {E : J → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, LocallyCompactSpace (E i)]
  {H : ∀ i, E i → Type} [∀ i x, NormedAddCommGroup (H i x)]
  [∀ i x, InnerProductSpace ℂ (H i x)] [∀ i x, CompleteSpace (H i x)]

/-- The outside eigenvalue identities and uniform bounds for a series of
induced actions reduce diffuseness to the interval variation and the analytic
conditions on the empty trace. -/
theorem IsUniformOutside.diffuse (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)
    (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure]
    (π : ∀ i x, C.AdelicUnitaryAction (H i x)) (D : ∀ i, E i → C.LeviSectionFamily)
    (A B : ∀ i x, H i x →L[ℂ] H i x)
    (hu : ∀ i (v : W), IsKPIntervalTwist (fun x => (D i x).parameter v.val))
    (hd : ∀ i, ∀ᵐ x ∂μ i, (π i x).HasDenseSections hV (D i x))
    (ha : ∀ i, ∀ᵐ x ∂μ i, ∀ y, A i x y ∈
      fixedSubspace ((π i x).action.comp (C.outsideLift V).subtype))
    (hc : ∀ i, ∀ᵐ x ∂μ i, IsTraceClass (B i x ∘L A i x))
    (hi : ∀ i, Integrable (fun x => operatorTrace (B i x ∘L A i x)) (μ i))
    (hs : Summable fun i => ∫ x, ‖operatorTrace (B i x ∘L A i x)‖ ∂μ i) (w : W) :
    KPDiffuseWordExpansion V r w (fun l =>
      ∑' i, ∫ x, kpIntertwinedWordTrace (A i x) (B i x) ((π i x).uniformLetters hV) l ∂μ i) := by
  refine KPDiffuseWordExpansion.of_interval_series μ A B (fun i x => (π i x).uniformLetters hV)
    (fun i x v => (D i x).parameter v.val) hu ?_ ?_ hc hi hs w
  · exact fun v j => ⟨hV.letterMass (v,j,false),fun i => Eventually.of_forall fun x =>
      (π i x).uniformLetters_le hV (v,j,false)⟩
  · intro i
    filter_upwards [hd i, ha i] with x hx hax
    exact fun a y => hx.fixed h1 hr a (hax y)

end Langlands.KazhdanPatterson.KPTraceCoverData
