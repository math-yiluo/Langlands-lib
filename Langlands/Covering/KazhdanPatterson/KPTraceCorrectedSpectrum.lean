import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedWords

/-! # Discrete Hecke words for the modified outside embeddings -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv

local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

/-- Pull back a local isotypic model along a power-preserving automorphism.
The fixed-line bound is for the new model at the original split subgroup. -/
theorem exists_changedTraceModel {e : (σ).Extension ≃* (σ).Extension} (hp : PreservesPowerCoordinates σ e) :
    letI := C.topology
    letI := (D).topology
    IsHomeomorph e →
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
    ∀ X, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (τ : Representation ℂ (σ).Extension V),
      IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ ((j).comp e.toMonoidHom) X ∧
        (fixedVectors τ (D).lift.range ≠ ⊥ → Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1) := by
  let := C.topology
  let := (D).topology
  intro he ν hν hfin X hX
  obtain ⟨V,_,_,τ,ha,hi,his,_⟩ := C.exists_tameTraceModel v hv ν hν hfin X hX
  let a : (σ).Extension ≃ₜ* (σ).Extension :=
    ⟨e,he.continuous,e.toEquiv.continuous_symm_iff.mpr he.isOpenMap⟩
  let τ' : Representation ℂ (σ).Extension V := τ.comp e.toMonoidHom
  have ha' : IsAdmissible τ' := isAdmissible_comp_continuousMulEquiv τ a ha
  have hi' : τ'.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff τ a).mpr hi
  refine ⟨V,inferInstance,inferInstance,τ',ha',hi',his.comp_group e.toMonoidHom _ (fun _ => rfl),?_⟩
  have hd (a b : Fin (r + 1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  refine kpTameSphericalFixedLine (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) hd (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
    τ' ha' hi' ?_
  intro b x
  change τ (e (inl σ b)) x = _
  rw [hp.coeff]
  exact (kpTraceIsotypic C v hX τ his hi).2 b x

end Local

variable {V : Finset (Global.FinitePlace K)}

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "E₀" => fun w : W => CompletionPadic.padicField w.val
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "place₀" => fun w : W => (Sum.inl w.val : KTheory.NumberFieldPlace K)
local notation "ι" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs

namespace CorrectedPlaces

/-- The local homomorphisms into the adelic extension after changing the
splitting coordinates at finitely many places. -/
def embedding
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : W) : ((σ₀) w).Extension →* C.datum.cocycle.Extension :=
  ((ι) w).comp (hδ.2.2 w).1.equiv.toMonoidHom

theorem embedding_eq
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : W) :
    ⇑(hδ.embedding C w) = C.datum.localEmbedding ((place₀) w) ∘ hδ.coordinate C w := by
  funext x
  rw [Function.comp_apply, hδ.coordinate_apply C w, ← C.traceLocalEquiv_embedding]
  rfl

theorem continuous_orbit
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : W) :
    letI := C.topology
    letI := (C.tameSplit w.val (hv w)).topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
    ∀ x, Continuous fun g => kpL2RightAction ν hν (hδ.embedding C w g) x := by
  let := C.topology
  let := (C.tameSplit w.val (hv w)).topology
  intro ν hν hfin x
  exact (C.continuous_twisted_orbit w.val (C.tameSplit w.val (hv w)) ν hν hfin x).comp
    (hδ.2.2 w).1.homeomorph.continuous

/-- Satake parameter of a discrete summand in a changed coordinate. -/
def parameter
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : W) :
    letI := C.topology
    letI := (C.tameSplit w.val (hv w)).topology
    letI : MeasurableSpace ((σ₀) w).Extension := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure ((σ₀) w).Extension) [μ.IsHaarMeasure], (HeightOneSpectrum.adicAbv K w.val).Completionˣ → Submodule ℂ (Lp ℂ 2 ν) → Eigenvalues (r + 1) := by
  let := C.topology
  let := (C.tameSplit w.val (hv w)).topology
  have := (C.tameSplit w.val (hv w)).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
  have := (C.tameSplit w.val (hv w)).t2Space
  have := localSplit_secondCountableTopology ((σ₀) w) (C.tameSplit w.val (hv w))
  let : MeasurableSpace ((σ₀) w).Extension := borel _
  have : BorelSpace ((σ₀) w).Extension := ⟨rfl⟩
  intro ν hν hfin μ hμ ϖ X
  let U := kpLiftOpenSubgroup ((σ₀) w) (C.tameSplit w.val (hv w))
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  exact kpLocalSphericalParameter hν μ (hδ.embedding C w) (hδ.continuous_orbit C w ν hν hfin) U hU
    (CompletionPadic.padicField w.val) (kpCoverStandardTest ((σ₀) w) μ U hU ϖ) X

/-- Trace expansion and uniform eigenvalue bounds for the changed embeddings. -/
theorem wordTrace
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) :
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
    let j := fun w : W => hδ.embedding C w
    let hc := fun w : W => hδ.continuous_orbit C w ν hν hfin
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
    let u := fun X (w : W) => hδ.parameter C w hν (μ w) (ϖ w) X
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
    hB ho hd hT hr hg hfix (fun X _ hX w => C.exists_changedTraceModel w.val (hv w)
      (hδ.2.2 w).1.preserves (hδ.2.2 w).1.homeomorph ν hν hfin X hX)

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
