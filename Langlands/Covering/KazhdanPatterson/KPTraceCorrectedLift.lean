import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCharacter
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedTarget
import Langlands.Covering.KazhdanPatterson.KPChangeLiftCentralCharacter

/-! # Local lifts on the corrected Satake fibre -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6400000

namespace Langlands.KazhdanPatterson

section Twist
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "G" => K.pointwiseMul (determinantTwist H c)

/-- The character by which the inverse coordinate change acts on a genuine model. -/
def inverseLevelTwist {E : Type} [Group E] {A : Type} [CommGroup A]
    (ε : FaithfulCoefficientCharacter A) (δ : E →* A) : E →* ℂˣ := (ε.val.comp δ)⁻¹

omit [NeZero n] in
theorem IsKPCharacterLift.comp_correction_symm
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (G).Extension V} {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε ρ π)
    {Ω : Subgroup.center (G).Extension →* ℂˣ} {δ : (G).Extension →* rootsOfUnity n F}
    (hδ : IsLevelCorrection G D ε Ω δ) :
    IsKPCharacterLift hn K H c D ε (ρ.comp hδ.equiv.symm.toMonoidHom) π := by
  let := D.topology
  have ho : IsOpen ((inverseLevelTwist ε δ).ker : Set (G).Extension) :=
    (hδ.1.comp (fun b => (ε.val b)⁻¹)).isOpen_fiber 1
  have hp (x) (hx : x ∈ determinantPowerPreimage G n) : inverseLevelTwist ε δ x = 1 := by
    change (ε.val (δ x))⁻¹ = 1
    rw [hδ.2.1 x hx, map_one, inv_one]
  have he : ρ.comp hδ.equiv.symm.toMonoidHom = twist (inverseLevelTwist ε δ) ρ := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro y
    change ρ ((inl G (δ x))⁻¹ * x) y = ((ε.val (δ x))⁻¹ : ℂˣ).val • ρ x y
    rw [← map_inv, map_mul, Module.End.mul_apply, h.2.1, map_inv]
  rw [he]
  exact h.twist_of_determinantPower hn K H c D ε _ ho hp

end Twist
end Langlands.KazhdanPatterson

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

open private CorrectedPlaces.model from Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCharacter
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r)

variable {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}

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

/-- A matching parameter and a corrected fixed vector determine a local
lift for the original embedding. -/
theorem lift_of_parameter
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm)
    (heK : ∀ x : K, e w.val (algebraMap K (FiniteCompletion K w.val) x) = algebraMap K Fv x)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hs : KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass))
    (hω : S.HasCentralCharacter ω)
    (hΩ : letI := C.topology
          IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val ω Ω)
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
      {X : Submodule ℂ (Lp ℂ 2 ν)},
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    HasKPCentralAction ν hν Ω X → hδ.fixedAt C w hν X →
    hδ.parameter C w hν μ ϖ X = kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w →
    IsKPFinitePlaceGlobalLift hζ w.val c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S X := by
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
  intro μ hμ ν hν hfin X hX hZ hx hu
  have := localSplit_secondCountableTopology σ D
  obtain ⟨U₁,_,_,ρ₀,_,hi₀,his₀,ha,hi,his,hg,hline⟩ := CorrectedPlaces.model C hδ w ν hν hfin X hX
  obtain ⟨A,B,_,_,_,_,τ,π,hb,db,hcomp,hL,ht⟩ :=
    C.localSphericalTarget_corrected e w (hv w) he heK hS hs hω hΩ (hδ.2.2 w).1 μ ϖ hϖ
  let ρ : Representation ℂ (σ).Extension U₁ := ρ₀.comp (a₀).toMonoidHom
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  have hc := hδ.continuous_orbit C w ν hν hfin
  have da := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j₀ hc U hU X ρ his hx ha.1)
  let E := CompletionPadic.padicField w.val
  let f := kpCoverStandardTest σ μ U hU ϖ
  have h0 := kpCoverStandardTest_zero σ μ U hU ϖ
  have hl := kpCoverStandardTest_last_isUnit σ μ U hU ϖ
  have heq : kpCoverStandardParameter σ μ U hU ϖ ρ ha da E =
      kpCoverStandardParameter σ μ U hU ϖ τ hb db E :=
    (kpLocalSphericalParameter_eq hν μ j₀ hc U hU E f X ρ ha da h0 hl his hx).symm.trans
      (hu.trans ht.symm)
  have hd (a b : Fin (r + 1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff w.val a b
  obtain ⟨a⟩ := equiv_of_kpCoverStandardParameter_fixedCentre hϖ (C.tameSplit_normalized w.val (hv w))
    (primitiveRoots_finitePlaceCompletion_nonempty hζ w.val)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast w.val (hv w)) (kpFinitePlace_rootsOfUnity_pow w.val)
    Hv c (Or.inr rfl) hd (kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property)
    ρ τ hgen ((kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs w.val Ω).comp
      (Subgroup.centerCongr a₀).toMonoidHom)
    (fun z => hZ.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs w.val his₀ hi₀ (Subgroup.centerCongr a₀ z))
    hL.1 μ ha hb hi hL.2.1 hg da db E heq
  refine ⟨A,B,_,_,_,_,τ.comp (a₀).symm.toMonoidHom,π,?_,hcomp,D,C.isHomeomorph_twisted w.val D,?_⟩
  · refine (his.of_precomp_equiv a.symm).comp_group _ _ ?_
    intro g
    exact congrArg j ((a₀).apply_symm_apply g)
  exact hL.2.comp_correction_symm (kpFinitePlace_natCast_ne_zero w.val)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w.val 0 C.hc C.ρ) Hv c D
    (kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property) (hδ.2.2 w).1

end Local

private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

/-- Every central summand selected by the corrected outside parameters
lifts at every finite place outside the comparison set. -/
theorem lift_on_fiber
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (i : kpTraceLinearIndex r V)
    (hi : i.val = PositiveRankCuspidalClass.ofFixedRank S.isoClass)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hω : S.HasCentralCharacter ω)
    (hΩ : letI := C.topology
          IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val ω Ω) :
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
    ∀ (X : J) (v : Global.FinitePlace K), v ∉ V →
      IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S X.val.val.val := by
  intro top ν hν hfin G S₀ t ms bs μt hμt ϖ hϖ hgen B J X v hv'
  let w : W := ⟨v,hv'⟩
  let u := fun X : hδ.traceIndex C hν B => fun w : W =>
    hδ.parameter C w hν (μt w) (ϖ w) X.val
  have hu := (kpTraceSatakeFamily.fiber_iff u i X.val.val).mp X.val.property
  obtain ⟨x, hx, hn, hf⟩ := X.val.val.property.2.2
  refine hδ.lift_of_parameter C e S w (he _) (heK _) hS (hi ▸ i.property) hω hΩ
    (hϖ w) (hgen w) (μt w) hν X.val.val.property.2.1 X.property ⟨x, hx, hn, hf w⟩ ?_
  rw [← hi]
  exact congrFun hu w

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
