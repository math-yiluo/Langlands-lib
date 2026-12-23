import Langlands.Covering.KazhdanPatterson.KPLeviModelAction
import Langlands.Covering.KazhdanPatterson.KPLeviUniformModels
import Langlands.Covering.KazhdanPatterson.KPLeviCompactMeans

/-! # Tame Hecke operators on sections valued in discrete Levi summands -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 16000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.Correspondence Langlands.Unramified
open Hecke BaseChange GeneralLinear ClosedSemidirect
open Hecke.HeckeAlgebra.Corner (doubleCoset)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Changing Haar measure preserves the normalized parameter. -/
theorem kpCoverStandardParameter_measure [TopologicalSpace σ.Extension]
    [IsTopologicalGroup σ.Extension] [T2Space σ.Extension] [LocallyCompactSpace σ.Extension]
    [TotallyDisconnectedSpace σ.Extension] [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
    (μ ν : Measure σ.Extension) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension)) (ϖ : Fˣ)
    (τ : Representation ℂ σ.Extension V) (ha : IsAdmissible τ)
    (hd : Module.finrank ℂ (fixedVectors τ K.toSubgroup) = 1)
    {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) :
    kpCoverStandardParameter σ μ K hK ϖ τ ha hd E = kpCoverStandardParameter σ ν K hK ϖ τ ha hd E := by
  have : Nontrivial (fixedVectors τ K.toSubgroup) := Module.nontrivial_of_finrank_eq_succ hd
  obtain ⟨x,hx⟩ := exists_ne (0 : fixedVectors τ K.toSubgroup)
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ (show x.val ≠ 0 from fun e => hx (Subtype.ext e))
  have eq (g : σ.Extension) :
      kpSphericalCornerCharacter μ τ ha K hK hd (doubleCoset K hK μ g) =
        kpSphericalCornerCharacter ν τ ha K hK hd (doubleCoset K hK ν g) := by
    have := finite_quotient_conjIntersectionSubgroup K hK g
    let := Fintype.ofFinite (K ⧸ conjIntersectionSubgroup K g)
    exact (kpCompactMean_doubleCoset μ K hK τ ha hd x L hL g).symm.trans
      (kpCompactMean_doubleCoset ν K hK τ ha hd x L hL g)
  apply eq_of_standardHeckeScalar_eq E
  intro i
  rw [kpCoverStandardParameter_spec,kpCoverStandardParameter_spec]
  unfold kpCoverStandardTest
  simp only [map_smul,eq]

variable {σ} {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn) {B : BlockShape (r+1)}
  {ρ : Representation ℂ (leviPreimage B σ) V} {f : σ.Extension → V}

include hD in
theorem IsKPLeviFixedSection.eq_zero (hf : IsKPLeviFixedSection D hn B ρ f)
    (hz : fixedVectors ρ (D.lift.range.comap (leviPreimage B σ).subtype) = ⊥) : f = 0 := by
  let := D.topology
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_nonarchimedean F (r+1)
  have := D.locallyCompactSpace
  have := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B
  have h : IsFixedSection (trivialRadicalCharacter T) (kpLiftOpenSubgroup σ D) ρ f := hf
  have h0 : f 1 = 0 := Submodule.mem_bot ℂ |>.mp (hz ▸ h.fixed hD.compact_open.1)
  funext x
  obtain ⟨p,k,rfl⟩ := exists_kpParabolic_mul_lift B hD x
  rw [h.2,← mul_one p.val,h.1,h0,map_zero]
  rfl
section Parameter
variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
  {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R] {Z : Submodule ℂ R}
  {ξ : Representation ℂ (leviPreimage B σ) R} {ϖ : Fˣ} {u : Eigenvalues (r+1)}

/-- Local model description of a parameter with no prescribed Haar measure. -/
def IsLeviModelParameter (ξ : Representation ℂ (leviPreimage B σ) R) (Z : Submodule ℂ R)
    (ϖ : Fˣ) (u : Eigenvalues (r+1)) : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  letI : MeasurableSpace σ.Extension := borel _
  haveI : BorelSpace σ.Extension := ⟨rfl⟩
  ∃ (Y : GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) ε)
    (hY : HasUnitaryLocalModel Y.obj.representation ξ Z),
    let I := ((kpNormalizedInduction σ D hn ε B).obj Y).obj
    ∃ (ν : Measure σ.Extension) (_ : ν.IsHaarMeasure) (hd : Module.finrank ℂ (fixedVectors I.representation
      D.lift.range) = 1), u = kpCoverStandardParameter σ ν (kpLiftOpenSubgroup σ D)
        (isCompact_kpLiftOpenSubgroup hD) ϖ I.representation
        (isAdmissible_kpNormalizedInduction σ D hn B ε Y hY.2.1) hd E

variable {hD ε E}

theorem IsLeviModelParameter.letters [Nontrivial Z]
    {τ : Representation ℂ (leviPreimage B σ) Z} (h : IsLeviModelParameter hD ε E ξ Z ϖ u)
    (he : ∀ g x, (τ g x).val = ξ g x.val) {s : σ.Extension → Z}
    (hf : IsKPLeviFixedSection D hn B τ s) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := D.t2Space
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (i : Fin (r+2)) (b : Bool) (x : σ.Extension) (L : Z →ₗ[ℂ] ℂ),
      let a := kpCoverStandardTest σ μ (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup hD) ϖ i
      let z := standardHeckeScalar E u i
      (∫ g, (if b then star a else a) g * L (s (x * g)) ∂μ) =
        (if b then starRingEnd ℂ z else z) * L (s x) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  obtain ⟨Y,hY,ν,hν,hd,rfl⟩ := h
  intro μ _ i b x L a z
  let I := ((kpNormalizedInduction σ D hn ε B).obj Y).obj
  have ha : IsAdmissible I.representation := isAdmissible_kpNormalizedInduction σ D hn B ε Y hY.2.1
  have hu := kpCoverStandardParameter_measure σ μ ν (kpLiftOpenSubgroup σ D)
    (isCompact_kpLiftOpenSubgroup hD) ϖ I.representation ha hd E
  refine Eq.trans ?_ (congrArg (fun t => (if b then starRingEnd ℂ (standardHeckeScalar E t i) else
    standardHeckeScalar E t i) * L (s x)) hu)
  exact IsKPLeviFixedSection.letters hD ε E (ρ := τ) (ξ := ξ) he hf ϖ μ Y hY hd i b x L
end Parameter
end Local

namespace KPTraceCoverData
open Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData Langlands.Analysis Covering.GenuineAutomorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  {C : KPTraceCoverData hζ (r+1) c} (v : Global.FinitePlace K)
  (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "D" => C.tameSplit v hv
local notation "G" => (σ).Extension
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "E" => CompletionPadic.padicField v
local notation "U" => kpLiftOpenSubgroup σ D
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)

/-- The standard and adjoint convolution formulas at a single finite place. -/
def HasTameSectionAction {V : Type} [AddCommGroup V] [Module ℂ V]
    (ϖ : Fvˣ) (u : Eigenvalues (r+1)) (f : G → V) : Prop :=
    letI := (D).topology
    haveI := (D).isTopologicalGroup
    haveI := (D).t2Space
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (i : Fin (r+2)) (b : Bool) (x : G) (L : V →ₗ[ℂ] ℂ),
      let a := kpCoverStandardTest σ μ U hU ϖ i
      let z := standardHeckeScalar E u i
      (∫ g, (if b then star a else a) g * L (f (x * g)) ∂μ) =
        (if b then starRingEnd ℂ z else z) * L (f x)

variable {v hv}

theorem HasTameSectionAction.zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (ϖ : Fvˣ) (u : Eigenvalues (r+1)) :
    HasTameSectionAction (C := C) v hv ϖ u (0 : G → V) := by
  intro μ _ i b x L a z
  simp only [Pi.zero_apply,map_zero,mul_zero,integral_zero]

/-- The model and the operator may use different Haar measures. -/
theorem HasLocalizedInduction.sectionAction {B : BlockShape (r+1)}
    {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R] {Z : Submodule ℂ R} [Nontrivial Z]
    {ξ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) B) R}
    {ρ : Representation ℂ (leviPreimage B σ) Z} {ϖ : Fvˣ} {u : Eigenvalues (r+1)}
    (h : C.HasLocalizedInduction v hv B ξ Z ϖ u)
    (he : ∀ g x, (ρ g x).val = ξ (C.twistedLeviEmbedding v B g) x.val)
    {f : G → Z} (hf : IsKPLeviFixedSection D hn B ρ f) :
    HasTameSectionAction (C := C) v hv ϖ u f := by
  exact IsLeviModelParameter.letters (hD := C.tameSplit_normalized v hv) (ε := εv) («E» := E)
    (ξ := ξ.comp (C.twistedLeviEmbedding v B)) (τ := ρ) (s := f) (ϖ := ϖ) (u := u) (Z := Z) h he hf

variable (v hv)

namespace LeviSummand
/-- Normalized fixed sections with values in the given discrete summand,
using its actual local action on the covered Levi. -/
def IsSectionAt {B : BlockShape (r+1)} {R : C.LeviQuotientData B} (T : C.LeviSummand B R)
    (f : G → T.val) : Prop :=
  IsKPLeviFixedSection D hn B (T.action.comp (C.twistedLeviEmbedding v B)) f

variable {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)
local notation "B" => kpLeviShape l hs
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B

/-- At a common good place, the standard and adjoint tests act via the
parameter of the summand. The formula also holds for nonspherical summands. -/
theorem integralAt (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hk : 0 < k)
    (hl : C.HasUniformLevels v) {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    {f : G → S.val} (hf : S.IsSectionAt v hv f) :
    HasTameSectionAction (C := C) v hv ϖ (S.parameters v) f := by
  by_cases h : S.IsSphericalAt v hv
  · let := C.topology
    let := C.datum.adelicTopology
    let : MeasurableSpace (LeftCosetSpace Λ) := borel _
    have := S.nontrivial
    exact (S.localizedInductionAt v hv h1 hr hk hl h hϖ).sectionAction
      (ρ := S.action.comp (C.twistedLeviEmbedding v B)) (fun _ _ => rfl) hf
  · have hz := IsKPLeviFixedSection.eq_zero (C.tameSplit_normalized v hv) («B» := B)
      (ρ := S.action.comp (C.twistedLeviEmbedding v B)) (f := f) hf (not_ne_iff.mp h)
    rw [hz]
    exact HasTameSectionAction.zero ϖ _

end LeviSummand
end KPTraceCoverData
end Langlands.KazhdanPatterson
