import Langlands.Covering.KazhdanPatterson.KPTameTraceModel
import Langlands.Covering.KazhdanPatterson.KPDiscreteWordTrace
import Langlands.Covering.KazhdanPatterson.KPCoverStandardTest
import Langlands.Covering.KazhdanPatterson.KPSignedSatakeComparison
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry

/-! # Tame spherical words on the discrete spectrum of a KP trace cover -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv

/-- Continuity of a local orbit for an arbitrary splitting of the twisted cover. -/
theorem continuous_twisted_orbit (S : LocalSplitData (projection σ)) :
    letI := C.topology
    letI := S.topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
    ∀ x, Continuous fun g => kpL2RightAction ν hν (j g) x := by
  classical
  let := C.topology
  have := C.group
  let := S.topology
  intro ν hν hfin x
  let := C.datum.adelicTopology
  let e := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).trans
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).symm
  have he : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr (C.isHomeomorph_twisted v S).isOpenMap
  have hj : Continuous j := (C.datum.continuous_localEmbedding C.levels (.inl v)).comp he
  exact (continuous_kpL2RightAction_orbit hν
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) C.levels C.proj (Nat.succ_ne_zero _) (fun a => Subtype.ext a.property) x).comp hj

/-- The parameter read from the normalized power double cosets on a subspace. -/
def tameParameter :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace (σ).Extension := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure (σ).Extension) [μ.IsHaarMeasure], Fvˣ → Submodule ℂ (Lp ℂ 2 ν) → Eigenvalues (r + 1) := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := (D).t2Space
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro ν hν hfin μ hμ ϖ X
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
  exact kpLocalSphericalParameter hν μ j (C.continuous_twisted_orbit v D ν hν hfin) U hU
    (CompletionPadic.padicField v) (kpCoverStandardTest σ μ U hU ϖ) X

end Local

variable (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "E₀" => fun w : W => CompletionPadic.padicField w.val

/-- Every word in the tame standard tests and their adjoints has an absolutely
convergent discrete trace expansion. Its parameter system depends only on the
local tests and the subspace. -/
theorem tameWordTrace
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    let top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν],
    let G := fun w : W => ((σ₀) w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let t : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S w).t2Space
    let sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
    let π := kpL2RightAction ν hν
    ∀ {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    ∀ {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}, IsTraceClass T → (∀ x, T x ∈ discretePart π) →
    (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) →
    (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x) →
    let u := fun X (w : W) => C.tameParameter w.val (hv w) hν (μ w) (ϖ w) X
    (∀ X, kpDiscreteTraceWeight B T X ≠ 0 → ∀ w i,
      ‖standardHeckeScalar ((E₀) w) (u X w) i‖ ≤ ∫ g, ‖f w i g‖ ∂μ w) ∧
    ∀ l : List (W × Fin (r + 2) × Bool),
      HasSum (fun X => kpDiscreteTraceWeight B T X *
        (l.map (KPSphericalCuspidalFamily.heckeLetters (u X))).prod)
        (operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f l ∘L T)) := by
  intro top ν hν hfin G S t tg t₂ sc ms bs μ hμ ϖ j hc U hU f π B hB ho hd T hT hr hg hfix u
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  have td : ∀ w, TotallyDisconnectedSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).totallyDisconnectedSpace
  have inv : ∀ w, (μ w).IsInvInvariant := fun w => by
    have : (μ w).IsMulRightInvariant :=
      ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
        (kpCover_modularCharacter ((σ₀) w) (S w) (kpFinitePlace_natCast_ne_zero w.val)) (μ w)
    exact HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant (μ w)
  exact kpDiscreteWordTrace (G := G) hν μ j hc U hU E₀ f
    (fun w => kpCoverStandardTest_zero ((σ₀) w) (μ w) (U w) (hU w) (ϖ w))
    (fun w => kpCoverStandardTest_last_isUnit ((σ₀) w) (μ w) (U w) (hU w) (ϖ w))
    hB ho hd hT hr hg hfix (fun X _ hX w => C.exists_tameTraceModel w.val (hv w) ν hν hfin X hX)

end Langlands.KazhdanPatterson.KPTraceCoverData
