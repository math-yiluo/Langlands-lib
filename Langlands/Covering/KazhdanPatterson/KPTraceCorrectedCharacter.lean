import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedIsolation
import Langlands.Covering.KazhdanPatterson.KPTraceFibreLift

/-! # Local characters on a fibre cut out in modified coordinates -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6400000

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

open GeneralLinear GeneralLinear.Iwasawa Langlands.Automorphic CompletionPadic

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

section Local
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : {v // v ∉ V})
local notation "σ" => (σ₀) w
local notation "Fv" => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "j" => (ι) w
local notation "D" => C.tameSplit w.val (hv w)
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w.val
local notation "a₀" => (hδ.2.2 w).1.equiv
local notation "j₀" => hδ.embedding C w

/-- The fixed vector condition at one place for the modified embedding. -/
def fixedAt :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant _ _ ν), Submodule ℂ (Lp ℂ 2 ν) → Prop := by
  let := C.topology
  intro ν hν X
  exact ∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ (D).lift.range, kpL2RightAction ν hν (j₀ g) x = x

private theorem model :
    letI := C.topology
    letI := (D).topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
    ∀ X, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (τ : Representation ℂ (σ).Extension U),
      IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ j X ∧
      let τ' : Representation ℂ (σ).Extension U := τ.comp (a₀).toMonoidHom
      IsAdmissible τ' ∧ τ'.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ' j₀ X ∧
      (∀ b x, τ' (inl σ b) x = ((kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property).val b : ℂ) • x) ∧
      (fixedVectors τ' (D).lift.range ≠ ⊥ → Module.finrank ℂ (fixedVectors τ' (D).lift.range) = 1) := by
  let := C.topology
  let := (D).topology
  intro ν hν hfin X hX
  let e := a₀
  have he := (hδ.2.2 w).1.homeomorph
  obtain ⟨U,_,_,τ,ha,hi,his,_⟩ := C.exists_tameTraceModel w.val (hv w) ν hν hfin X hX
  let a : (σ).Extension ≃ₜ* (σ).Extension :=
    ⟨e,he.continuous,e.toEquiv.continuous_symm_iff.mpr he.isOpenMap⟩
  let τ' : Representation ℂ (σ).Extension U := τ.comp e.toMonoidHom
  have ha' : IsAdmissible τ' := isAdmissible_comp_continuousMulEquiv τ a ha
  have hi' : τ'.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff τ a).mpr hi
  have hg (b x) : τ' (inl σ b) x =
      ((kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property).val b : ℂ) • x := by
    change τ (a₀ (inl σ b)) x = _
    rw [(hδ.2.2 w).1.preserves.coeff]
    exact (kpTraceIsotypic C w.val hX τ his hi).2 b x
  refine ⟨U,inferInstance,inferInstance,τ,ha,hi,his,ha',hi',his.comp_group e.toMonoidHom _ (fun _ => rfl),hg,?_⟩
  have hd (a b : Fin (r + 1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff w.val a b
  exact kpTameSphericalFixedLine (C.tameSplit_normalized w.val (hv w))
    (primitiveRoots_finitePlaceCompletion_nonempty hζ w.val)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast w.val (hv w)) (kpFinitePlace_rootsOfUnity_pow w.val)
    Hv c (Or.inr rfl) hd (kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property)
    τ' ha' hi' hg

/-- Coincidence of the modified parameters at a common centre forces equality
of the distribution characters for the original embeddings. -/
theorem character_eq
    {ϖ : Fvˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (hgen : HasKPStandardGenerators Fv r ϖ) :
    letI := C.topology
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
    letI := (D).t2Space
    letI := (D).locallyCompactSpace
    letI := (D).totallyDisconnectedSpace
    letI : MeasurableSpace (σ).Extension := borel _
    letI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure (σ).Extension) [μ.IsHaarMeasure]
      {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant _ _ ν) [IsFiniteMeasure ν]
      {X Y : Submodule ℂ (Lp ℂ 2 ν)},
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    HasKPCentralAction ν hν Ω X → HasKPCentralAction ν hν Ω Y →
    hδ.fixedAt C w hν X → hδ.fixedAt C w hν Y →
    hδ.parameter C w hν μ ϖ X = hδ.parameter C w hν μ ϖ Y →
    kpIsotypicCharacter μ hν j X = kpIsotypicCharacter μ hν j Y := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ hμ ν hν hfin X Y hX hY hΩ hΩ' hx hy he
  have := localSplit_secondCountableTopology σ D
  obtain ⟨U₁,_,_,ρ₀,ha₀,hi₀,his₀,ha,hi,his,hg,hline⟩ := hδ.model C w ν hν hfin X hX
  obtain ⟨U₂,_,_,τ₀,hb₀,hj₀,hjs₀,hb,hj,hjs,_,hline'⟩ := hδ.model C w ν hν hfin Y hY
  let ρ : Representation ℂ (σ).Extension U₁ := ρ₀.comp (a₀).toMonoidHom
  let τ : Representation ℂ (σ).Extension U₂ := τ₀.comp (a₀).toMonoidHom
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  have hc := hδ.continuous_orbit C w ν hν hfin
  have da := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j₀ hc U hU X ρ his hx ha.1)
  have db := hline' (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j₀ hc U hU Y τ hjs hy hb.1)
  let E := CompletionPadic.padicField w.val
  let f := kpCoverStandardTest σ μ U hU ϖ
  have h0 := kpCoverStandardTest_zero σ μ U hU ϖ
  have hl := kpCoverStandardTest_last_isUnit σ μ U hU ϖ
  have heq : kpCoverStandardParameter σ μ U hU ϖ ρ ha da E =
      kpCoverStandardParameter σ μ U hU ϖ τ hb db E :=
    (kpLocalSphericalParameter_eq hν μ j₀ hc U hU E f X ρ ha da h0 hl his hx).symm.trans
      (he.trans (kpLocalSphericalParameter_eq hν μ j₀ hc U hU E f Y τ hb db h0 hl hjs hy))
  have hd (a b : Fin (r + 1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff w.val a b
  obtain ⟨e⟩ := equiv_of_kpCoverStandardParameter_fixedCentre hϖ (C.tameSplit_normalized w.val (hv w))
    (primitiveRoots_finitePlaceCompletion_nonempty hζ w.val)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast w.val (hv w)) (kpFinitePlace_rootsOfUnity_pow w.val)
    Hv c (Or.inr rfl) hd (kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property)
    ρ τ hgen ((kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs w.val Ω).comp
      (Subgroup.centerCongr a₀).toMonoidHom)
    (fun z => hΩ.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs w.val his₀ hi₀ (Subgroup.centerCongr a₀ z))
    (fun z => hΩ'.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs w.val hjs₀ hj₀ (Subgroup.centerCongr a₀ z))
    μ ha hb hi hj hg da db E heq
  rw [kpIsotypicCharacter_eq μ ha₀ his₀ hi₀, kpIsotypicCharacter_eq μ hb₀ hjs₀ hj₀]
  refine Character.distribution_eq_of_equivariant μ ρ₀ ha₀ τ₀ hb₀ e.toLinearEquiv ?_
  intro g x
  obtain ⟨g,rfl⟩ := (a₀).surjective g
  exact LinearMap.congr_fun (e.isIntertwining' g) x

end Local

attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r)

section Transport
variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D" => C.tameSplit v hv
local notation "Lift" => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e

private theorem lift_of_character_eq :
    letI := C.topology
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
    letI := (D).t2Space
    letI := (D).locallyCompactSpace
    letI := (D).totallyDisconnectedSpace
    letI : MeasurableSpace (σ).Extension := borel _
    letI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure (σ).Extension) [μ.IsHaarMeasure]
      {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant _ _ ν) [IsFiniteMeasure ν]
      {X Y : Submodule ℂ (Lp ℂ 2 ν)},
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    kpIsotypicCharacter μ hν (kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs) X =
      kpIsotypicCharacter μ hν (kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs) Y →
    Lift ν hν S X → Lift ν hν S Y := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ hμ ν hν hfin X Y hY heq
  rintro ⟨Wt, W₀, a, b, d, f, τt, τ, his, hc, D', ht, hl⟩
  have hl' := hl.change_split (D' := D) (kpLocalTopology_eq ht (C.isHomeomorph_twisted v D))
  obtain ⟨ha, _⟩ := hl'.2.2.2
  obtain ⟨U, _, _, ρ, hb, hi, hjs, _⟩ := C.exists_tameTraceModel v hv ν hν hfin Y hY
  rw [kpIsotypicCharacter_eq μ ha his hl'.1, kpIsotypicCharacter_eq μ hb hjs hi] at heq
  obtain ⟨u⟩ := CharacterSeparation.nonempty_equiv_of_distribution_eq μ ha hb hl'.1 hi heq
  exact ⟨Wt, W₀, a, b, d, f, τt, τ, hjs.of_precomp_equiv u, hc, D', ht, hl⟩

end Transport

private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

/-- Genuine central summands on the prescribed Satake fibre, formed using
the modified parameters. -/
abbrev fiber
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (i : kpTraceLinearIndex r V) :
    let _top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
    let G := fun w : W => ((σ₀) w).Extension
    let S₀ := fun w : W => C.tameSplit w.val (hv w)
    let _t : ∀ w, TopologicalSpace (G w) := fun w => (S₀ w).topology
    let _ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    ∀ (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
      (_ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    Set (Submodule ℂ (Lp ℂ 2 ν)) → Type := by
  intro top ν hν hfin G S₀ t ms μt hμt ϖ B
  let u := fun X : hδ.traceIndex C hν B => fun w : W =>
    hδ.parameter C w hν (μt w) (ϖ w) X.val
  exact kpTraceCentralIndex hν Ω (fun X : kpTraceFiber (kpTraceSatakeFamily u) i => X.val.val)

/-- On the modified Satake fibre at fixed centre all original outside
characters agree. A witness of lifting at a place transfers to every summand. -/
theorem character_and_lift_on_fiber
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (i : kpTraceLinearIndex r V) :
    let _top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
    let G := fun w : W => ((σ₀) w).Extension
    let S₀ := fun w : W => C.tameSplit w.val (hv w)
    let _t : ∀ w, TopologicalSpace (G w) := fun w => (S₀ w).topology
    let _ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let _bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : W, IsUniformizingElement (ValuativeRel.valuation
      (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
    (∀ w : W, HasKPStandardGenerators (HeightOneSpectrum.adicAbv K w.val).Completion r (ϖ w)) →
    ∀ (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    let J := hδ.fiber C i hν μt ϖ B
    let P := fun (w : W) (X : J) => IsKPFinitePlaceGlobalLift hζ w.val c C.hc C.ρ C.hJ C.s C.hs
      C.ε.val C.ε.property e ν hν S X.val.val.val
    ∀ (X Y : J) (w : W),
      letI := (S₀ w).isTopologicalGroup
      letI := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      letI := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      letI := (S₀ w).t2Space
      letI := (S₀ w).locallyCompactSpace
      letI := (S₀ w).totallyDisconnectedSpace
      kpIsotypicCharacter (μt w) hν ((ι) w) X.val.val.val =
        kpIsotypicCharacter (μt w) hν ((ι) w) Y.val.val.val ∧
      (P w X → P w Y) := by
  intro top ν hν hfin G S₀ t ms bs μt hμt ϖ hϖ hgen B J P X Y w
  dsimp only
  let u := fun X : hδ.traceIndex C hν B => fun w : W =>
    hδ.parameter C w hν (μt w) (ϖ w) X.val
  have he (Z₀ : J) := (kpTraceSatakeFamily.fiber_iff u i Z₀.val.val).mp Z₀.val.property
  obtain ⟨x, hx, hn, hf⟩ := X.val.val.property.2.2
  obtain ⟨y, hy, hn', hf'⟩ := Y.val.val.property.2.2
  have heq := hδ.character_eq C w (hϖ w) (hgen w) (μt w) hν
    X.val.val.property.2.1 Y.val.val.property.2.1 X.property Y.property
    ⟨x, hx, hn, hf w⟩ ⟨y, hy, hn', hf' w⟩ (congrFun ((he X).trans (he Y).symm) w)
  exact ⟨heq, lift_of_character_eq C e S w.val (hv w) (μt w) hν Y.val.val.property.2.1 heq⟩

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
