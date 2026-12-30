import Langlands.Covering.KazhdanPatterson.KPLeviSectionAction
import Langlands.Covering.KazhdanPatterson.KPLeviTameAction
import Langlands.Representation.Character.CornerTrace
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Tame operators in Hilbert representations of the adelic cover -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 30000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory NumberField IsDedekindDomain KTheory TraceFormula.RestrictedTensor
open Langlands.Global GlobalClassFieldTheory.Reciprocity Langlands.Unramified Langlands.Correspondence
open GeneralLinear.Iwasawa (IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

private theorem hecke_corner {A G₀ H Z : Type} [Group A] [Group G₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [AddCommGroup Z] [Module ℂ Z]
    [TopologicalSpace G₀] [IsTopologicalGroup G₀] [MeasurableSpace G₀] [BorelSpace G₀]
    [T2Space G₀] [SecondCountableTopology G₀]
    {π : A →* (H →L[ℂ] H)} {P : KPSectionRealization π Z} {x : P.space} {j : G₀ →* A}
    (μ : Measure G₀) [μ.IsHaarMeasure]
    (hn : ∀ a y, ‖π a y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => π (j g) y)
    (hj : IsCentralizerFactor j) (K : OpenSubgroup G₀) (hK : IsCompact (K : Set G₀))
    (hk : ∀ a, (∀ g, Commute a (j g)) → ∀ (k : K) g,
      P.slice j x a (g * k.val) = P.slice j x a g)
    (f : Hecke.HeckeAlgebra.Corner μ K hK) (c : ℂ)
    (h : ∀ a, (∀ g, Commute a (j g)) → ∀ g (L : Z →ₗ[ℂ] ℂ),
      (∫ y, f y * L (P.slice j x a (g * y)) ∂μ) = c * L (P.slice j x a g)) :
    heckeOperator μ π j hn hc (Character.cornerTestFunction μ K hK f) (P.realize x) =
      c • P.realize x :=
  KPSectionRealization.hecke_of_slice μ hn hc hj K hk (Character.cornerTestFunction μ K hK f) c h

private theorem hecke_corner_star {A G₀ H : Type} [Group A] [Group G₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] [T2Space G₀] [SecondCountableTopology G₀]
    (μ : Measure G₀) [μ.IsHaarMeasure] [μ.IsInvInvariant]
    (π : A →* (H →L[ℂ] H)) (j : G₀ →* A)
    (hn : ∀ a y, ‖π a y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => π (j g) y)
    (K : OpenSubgroup G₀) (hK : IsCompact (K : Set G₀)) (f : Hecke.HeckeAlgebra.Corner μ K hK) :
    heckeOperator μ π j hn hc (Character.cornerTestFunction μ K hK (star f)) =
      (heckeOperator μ π j hn hc (Character.cornerTestFunction μ K hK f)).adjoint :=
  TraceFormula.integratedIsometricAction_conjInv μ (π.comp j) (fun g x => hn (j g) x)
    (fun x => (hc x).aestronglyMeasurable) (Character.cornerTestFunction μ K hK f)
    ((Character.cornerTestFunction μ K hK f).integrable μ)
    ((Character.cornerTestFunction μ K hK (star f)).integrable μ)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem right_of_fixed
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} {σ₀ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
    {D₀ : LocalSplitData (projection σ₀)} {hn : (n : F) ≠ 0} {B : GeneralLinear.BlockShape (r+1)}
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (leviPreimage B σ₀) V}
    {f : σ₀.Extension → V} (hf : IsKPLeviFixedSection D₀ hn B ρ f) :
    letI := D₀.topology
    ∀ (k : kpLiftOpenSubgroup σ₀ D₀) (g : σ₀.Extension), f (g * k.val) = f g := hf.2

section Local
open GeneralLinear
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {σ₀ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D₀ : LocalSplitData (projection σ₀)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ₀ D₀ hn)
  {A H : Type} [Group A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →* (H →L[ℂ] H)) (j : σ₀.Extension →* A)
  (hi : ∀ a y, ‖π a y‖ = ‖y‖)
  (hc : letI := D₀.topology
        ∀ y, Continuous fun g => π (j g) y)
local notation "U₀" => kpLiftOpenSubgroup σ₀ D₀
local notation "hU₀" => isCompact_kpLiftOpenSubgroup hD

private def localLetter (ϖ : Fˣ) (i : Fin (r+2)) (b : Bool) : H →L[ℂ] H := by
  let := D₀.topology
  have := D₀.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D₀.t2Space
  have := D₀.locallyCompactSpace
  have := localSplit_secondCountableTopology σ₀ D₀
  let : MeasurableSpace σ₀.Extension := borel _
  have : BorelSpace σ₀.Extension := ⟨rfl⟩
  let μ : Measure σ₀.Extension := Measure.haar
  let t := kpCoverStandardTest σ₀ μ U₀ hU₀ ϖ i
  exact heckeOperator μ π j hi hc (Character.cornerTestFunction μ U₀ hU₀ (if b then star t else t))

private def LocalOperatorAction {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (ϖ : Fˣ) (u : Eigenvalues (r+1))
    (f : σ₀.Extension → Z) : Prop :=
      letI := D₀.topology
      haveI := D₀.isTopologicalGroup
      haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
      haveI := D₀.t2Space
      letI : MeasurableSpace σ₀.Extension := borel _
      haveI : BorelSpace σ₀.Extension := ⟨rfl⟩
      ∀ (μ : Measure σ₀.Extension) [μ.IsHaarMeasure] (i : Fin (r+2)) (b : Bool)
          (g : σ₀.Extension) (L : Z →ₗ[ℂ] ℂ),
        let t := kpCoverStandardTest σ₀ μ U₀ hU₀ ϖ i
        let z := standardHeckeScalar E u i
        (∫ y, (if b then star t else t) y * L (f (g * y)) ∂μ) =
          (if b then starRingEnd ℂ z else z) * L (f g)

set_option maxHeartbeats 60000 in
private theorem localLetter_apply {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (hj : IsCentralizerFactor j)
    (P : KPSectionRealization π Z) (x : P.space) (ϖ : Fˣ) (u : Eigenvalues (r+1))
    (T : (σ₀.Extension → Z) → Prop)
    (hk : ∀ {f}, T f → ∀ (k : D₀.lift.range) g, f (g * k.val) = f g)
    (ht : ∀ {f}, T f → LocalOperatorAction hD E ϖ u f)
    (hx : ∀ a, (∀ g, Commute a (j g)) → T (P.slice j x a))
    (i : Fin (r+2)) (b : Bool) :
    let z := standardHeckeScalar E u i
    localLetter hD π j hi hc ϖ i b (P.realize x) = (if b then starRingEnd ℂ z else z) • P.realize x := by
  let := D₀.topology
  have := D₀.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D₀.t2Space
  have := D₀.locallyCompactSpace
  have := localSplit_secondCountableTopology σ₀ D₀
  let : MeasurableSpace σ₀.Extension := borel _
  have : BorelSpace σ₀.Extension := ⟨rfl⟩
  let μ : Measure σ₀.Extension := Measure.haar
  let t := kpCoverStandardTest σ₀ μ U₀ hU₀ ϖ i
  intro z
  exact hecke_corner (P := P) (x := x) (j := j) μ hi hc hj U₀ hU₀
    (fun a ha => hk (hx a ha)) (if b then star t else t)
    (if b then starRingEnd ℂ z else z) (fun a ha => ht (hx a ha) μ i b)

private theorem localLetter_adjoint (ϖ : Fˣ) (i : Fin (r+2)) :
    localLetter hD π j hi hc ϖ i true = (localLetter hD π j hi hc ϖ i false).adjoint := by
  let := D₀.topology
  have := D₀.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D₀.t2Space
  have := D₀.locallyCompactSpace
  have := localSplit_secondCountableTopology σ₀ D₀
  let : MeasurableSpace σ₀.Extension := borel _
  have : BorelSpace σ₀.Extension := ⟨rfl⟩
  let μ : Measure σ₀.Extension := Measure.haar
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ₀ D₀ hn) μ
  have : μ.IsInvInvariant :=
    HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  exact hecke_corner_star μ π j hi hc U₀ hU₀ (kpCoverStandardTest σ₀ μ U₀ hU₀ ϖ i)

end Local

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
  (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "D" => C.tameSplit v hv
local notation "G" => (σ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

theorem twistedEmbedding_factor : IsCentralizerFactor (C.twistedEmbedding v) := by
  intro a
  obtain ⟨z,hz,y,he,_⟩ := C.datum.exists_eq_localCommutant_mul_localEmbedding (.inl v) a
  obtain ⟨t,rfl⟩ := (C.traceLocalEquiv v).surjective y
  refine ⟨z,?_,t,?_⟩
  · intro g
    unfold twistedEmbedding
    rw [C.traceLocalEquiv_embedding]
    exact (show Commute _ z from C.datum.mem_localCommutant.mp hz _).symm
  · unfold twistedEmbedding
    rw [C.traceLocalEquiv_embedding]
    exact he

theorem continuous_twistedEmbedding (S : LocalSplitData (projection σ)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI := S.topology
    Continuous (C.twistedEmbedding v) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := S.topology
  let e := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).trans
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).symm
  have he : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr (C.isHomeomorph_twisted v S).isOpenMap
  exact (C.datum.continuous_localEmbedding C.levels (.inl v)).comp he

/-- A unitary adelic action with continuous orbits in the topology of the trace cover. -/
structure AdelicUnitaryAction (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  action : C.datum.cocycle.Extension →* (H →L[ℂ] H)
  isometry : ∀ a x, ‖action a x‖ = ‖x‖
  continuous : letI := C.topology
               letI := C.datum.adelicTopology
               ∀ x, Continuous fun a => action a x

namespace AdelicUnitaryAction
variable {C} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : C.AdelicUnitaryAction H)

omit [CompleteSpace H] in
theorem localContinuous :
    letI := (D).topology
    ∀ x, Continuous fun g => π.action (C.twistedEmbedding v g) x := by
  let := C.topology
  let := C.datum.adelicTopology
  let := (D).topology
  exact fun x => (π.continuous x).comp (C.continuous_twistedEmbedding v D)

/-- The single-place operator for one standard test or its adjoint. -/
def letter (ϖ : Fvˣ) (i : Fin (r+2)) (b : Bool) : H →L[ℂ] H :=
  localLetter (C.tameSplit_normalized v hv) π.action (C.twistedEmbedding v) π.isometry
    (π.localContinuous v hv) ϖ i b

open CompletionPadic PadicField.TopologicalData Langlands.Analysis Covering.GenuineAutomorphic
open GeneralLinear
set_option allowUnsafeReducibility true in
attribute [local irreducible] kpFinitePlaceTwistedCocycle tameSplit

/-- Conjugate inversion on the local corner implements the Hilbert adjoint. -/
theorem letter_adjoint (ϖ : Fvˣ) (i : Fin (r+2)) :
    π.letter v hv ϖ i true = (π.letter v hv ϖ i false).adjoint := by
  unfold letter
  exact localLetter_adjoint (C.tameSplit_normalized v hv) π.action (C.twistedEmbedding v)
    π.isometry (π.localContinuous v hv) ϖ i

theorem letter_of_action {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (P : KPSectionRealization π.action Z) (x : P.space) (ϖ : Fvˣ) (u : Eigenvalues (r+1))
    (A : (G → Z) → Prop)
    (hk : ∀ {f}, A f → ∀ (k : (D).lift.range) g, f (g * k.val) = f g)
    (ht : ∀ {f}, A f → HasTameSectionAction (C := C) v hv ϖ u f)
    (hx : ∀ a, (∀ g, Commute a (C.twistedEmbedding v g)) → A (P.slice (C.twistedEmbedding v) x a))
    (i : Fin (r+2)) (b : Bool) :
    let z := standardHeckeScalar (CompletionPadic.padicField v) u i
    π.letter v hv ϖ i b (P.realize x) = (if b then starRingEnd ℂ z else z) • P.realize x := by
  unfold letter
  refine localLetter_apply (F := Fv) (σ₀ := σ) (D₀ := D) (Z := Z) (C.tameSplit_normalized v hv)
    π.action (C.twistedEmbedding v) π.isometry (π.localContinuous v hv) (CompletionPadic.padicField v)
    (C.twistedEmbedding_factor v) P x ϖ u A hk ?_ hx i b
  intro f hf
  have h := ht hf
  unfold HasTameSectionAction at h
  unfold LocalOperatorAction
  exact h

variable {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)
  (P : KPSectionRealization π.action S.val)

/-- A section has the normalized Levi covariance and spherical level on
all translates by the centralizer of a local factor. -/
def IsFixedAt (x : P.space) : Prop :=
  ∀ a, (∀ g, Commute a (C.twistedEmbedding v g)) → S.IsSectionAt v hv (P.slice (C.twistedEmbedding v) x a)

theorem fixed_rightAt {f : G → S.val} (hf : S.IsSectionAt v hv f) :
    ∀ (k : (D).lift.range) g, f (g * k.val) = f g :=
  right_of_fixed (B := kpLeviShape l hs) (D₀ := D) (hn := kpFinitePlace_natCast_ne_zero (n := n) v)
    (f := f) (ρ := S.action.comp (C.twistedLeviEmbedding v (kpLeviShape l hs))) hf

end AdelicUnitaryAction
end Langlands.KazhdanPatterson.KPTraceCoverData
