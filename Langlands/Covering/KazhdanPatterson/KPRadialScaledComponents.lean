import Langlands.Covering.KazhdanPatterson.KPRadialComponents
import Langlands.Covering.KazhdanPatterson.KPRadialCutoffGlobalization
import Langlands.Covering.KazhdanPatterson.KPScaledPositivePair
import Langlands.TraceFormula.LocalDeterminantUnitSelectorOfCompletion

/-! # Radial globalization with a positive matching pair at any free finite place -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Topology
open scoped ComplexOrder
namespace Langlands.TraceFormula
open Langlands.Global Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open Langlands.KazhdanPatterson EllipticTrace Langlands.GeneralLinear Langlands.BaseChange
  Langlands.QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
set_option backward.isDefEq.respectTransparency false
section Local
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (w : FinitePlace K)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) (e : FiniteCompletion K w ≃+* F) (he : Continuous e) (he' : Continuous e.symm)

def KPScaledCutoff (n : ℕ) (e : FiniteCompletion K w ≃+* F) (he : Continuous e) (he' : Continuous e.symm)
    (W : Set (GeneralLinear (m+1) F)) (φ : SchwartzBruhat (FiniteLocalGL K (m+1) w)) : Prop :=
  ∃ f : SchwartzBruhat (GeneralLinear (m+1) F), IsScaledTest n W f ∧
    φ = Hecke.TestFunction.pullback (fieldEquiv (m+1) e he he').toHomeomorph f

#check KPScaledCutoff

theorem kpScaledCutoffs [CharZero F] [NeZero n] (W : Set (GeneralLinear (m+1) F))
    (hW : W ∈ 𝓝 1) :
    KPAdmitsEllipticCutoffs w (KPScaledCutoff (m := m) w n e he he' W) := by
  let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
  have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
  let E := fieldEquiv (m+1) e he he'
  intro x hx U hU
  have hx' : IsRegularElliptic (E x) := by
    apply isRegularElliptic_of_map (m+1) e.symm.toRingHom
    change IsRegularElliptic (E.symm (E x))
    rwa [E.symm_apply_apply]
  have hV : E.symm ⁻¹' U ∈ 𝓝 (E x) := E.symm.continuous.continuousAt (by
    change U ∈ 𝓝 (E.symm (E x))
    rwa [E.symm_apply_apply])
  obtain ⟨f,hf,hs,ho⟩ := kpScaledTraceTest F m n (NeZero.ne n) (E x) hx' W hW _ hV
  refine ⟨Hecke.TestFunction.pullback E.toHomeomorph f,⟨f,hf,rfl⟩,?_,?_⟩
  · let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
    have : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
    let : MeasurableSpace (FiniteLocalGL K (m+1) w) := borel _
    have : BorelSpace (FiniteLocalGL K (m+1) w) := ⟨rfl⟩
    intro μ _ μx _ _ ν hν
    let Q := WeightedOrbitalEquiv.centralizerEquiv E x
    have := E.isHaarMeasure_map μ
    have := Q.isHaarMeasure_map μx
    have := isMulRightInvariant_map Q μx
    have hc := WeightedOrbitalEquiv.isCompatible_map E x μ μx ν hν
    change orbitalIntegral x ν (⇑f ∘ E) ≠ 0
    rw [← orbitalIntegral_map_quotientEquiv E x ν f]
    exact (ho (μ.map E) (μx.map Q) _ hc).ne'
  · rw [Hecke.TestFunction.tsupport_eq_support]
    intro g hg
    have hh : E.symm (E g) ∈ U := hs (subset_tsupport (f : GeneralLinear (m+1) F → ℂ)
      (show E g ∈ Function.support f from hg))
    rwa [E.symm_apply_apply] at hh

end Local
end Langlands.TraceFormula

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain Langlands.Global Langlands.Automorphic Langlands.TraceFormula
open scoped KPTracePlace
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity GeneralLinear JacquetLanglands
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
local notation "Place" => HeightOneSpectrum (𝓞 K)
open _root_.MeasureTheory KPArchRadial Langlands.Analysis.OperatorIdeals
open private kpLocalOccurrence KPTraceCoverData.realizeTwist from
  Langlands.Covering.KazhdanPatterson.KPGlobalizeComponents

open private distribution_pullback_to_completion from
  Langlands.TraceFormula.LocalDeterminantUnitSelectorOfCompletion
open HarmonicAnalysis DiscreteSeriesSelection LocalField

private local instance (K : Type) [Field K] [NumberField K] (m : ℕ) (w : Global.FinitePlace K) :
    MeasurableSpace (FiniteLocalGL K m w) := borel _
private local instance (K : Type) [Field K] [NumberField K] (m : ℕ) (w : Global.FinitePlace K) :
    BorelSpace (FiniteLocalGL K m w) := ⟨rfl⟩

namespace KPTraceCoverData
variable {c : ℤ} {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  [CompactSpace (AdeleQuotient K)]

private theorem scaledPositiveComponent (S : KPLinearIndex K r)
    (D : CuspidalSpectralPresentation.{0, 0} S.val) (w : Place)
    (e : FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : Continuous e) (he' : Continuous e.symm)
    (hi : (D.localComponent w).IsIrreducible)
    (hs : letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
          haveI : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
          IsSquareIntegrable (D.localComponent w).representation)
    (ha : (D.localComponent w).IsAdmissible)
    (L : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ)))
    (W : Set (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K w).Completion))
    (hmatch : letI := Fintype.ofFinite (rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion)
              HasScaledPowerMatch (kpFinitePlace_natCast_ne_zero w)
                (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w 0 C.hc C.ρ)
                (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w) c L W)
    (hcut : letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
            haveI : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
            haveI := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r+1)
            haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r+1)
            haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r+1)
            ∃ φ : SchwartzBruhat (FiniteLocalGL K (r+1) w), KPScaledCutoff w n e he he' W φ ∧
              ∃ (ν : Measure (FiniteLocalGL K (r+1) w)) (_ : ν.IsHaarMeasure),
                Character.distribution ν (D.localComponent w).representation ha φ ≠ 0)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (hχ : S.val.HasCentralCharacter χ)
    (ht : ∀ b : rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion,
      kpTraceLocalCharacter w χ e b.val = 1) :
    ∃ (a : C.Component w) (s : (C.tracePlace a).TwistedModel),
      C.RealizedTwist S.val e a s ∧ s.χ = 1 ∧ (C.tracePlace a).HasPositivePair := by
  let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
  have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
  let E := fieldEquiv (r+1) e he he'
  let ρ := (D.localComponent w).representation.comp E.symm.toMonoidHom
  have hsq : IsSquareIntegrable ρ := hs.comp_equiv E.symm
  have hir : Representation.IsIrreducible ρ :=
    (isIrreducible_comp_continuousMulEquiv_iff _ E.symm).mpr hi
  have ho : IsCuspidalRealizationLocalComponent S.val w
      (ρ.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) := by
    have heq : ρ.comp (Matrix.GeneralLinearGroup.map e.toRingHom) = (D.localComponent w).representation := by
      ext g : 1
      exact congrArg (D.localComponent w).representation (E.symm_apply_apply g)
    rw [heq]
    exact kpLocalOccurrence S.val D w _ (Representation.Equiv.refl _)
  obtain ⟨ω,hω⟩ := exists_hasScalarCharacter_generalLinear ρ hsq.isAdmissible hir
  have hw := eq_kpTraceLocalCharacter hχ w e ho hω
  let a : C.Component w := ⟨L, SmoothRep.of ρ hsq.isAdmissible.1, hsq, hir, ω, hω,
    fun z => (DFunLike.congr_fun hw z.val).trans (ht z)⟩
  let s : (C.tracePlace a).TwistedModel :=
    ⟨a.π, a.hs.isAdmissible, 1, by simp, by simp, fun _ _ => rfl, by
      rw [MonoidHom.one_comp,twist_one]
      exact Representation.Equiv.refl _⟩
  refine ⟨a,s,?_,rfl,?_⟩
  · refine ⟨fun _ _ => rfl,hir,hsq,id,ho,ω,hω,a.hω,fun z => ?_⟩
    exact (one_mul (ω z)).symm
  have := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r+1)
  let p := C.tracePlace a
  have hμ : p.μ.IsHaarMeasure := (kpLocalSheetMeasure p.D p.ν).choose_spec.1
  let : MeasurableSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K w).Completion) := borel _
  have : BorelSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K w).Completion) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w).Completion (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w).Completion (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (HeightOneSpectrum.adicAbv K w).Completion (r+1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology (HeightOneSpectrum.adicAbv K w).Completion (r+1)
  obtain ⟨φ,⟨f,hf,rfl⟩,ν,hν,hne⟩ := hcut
  have := E.isHaarMeasure_map ν
  have h := distribution_pullback_to_completion E ν (D.localComponent w).representation ha hsq.isAdmissible f
  have h' := ne_of_eq_of_ne h.symm hne
  apply kpScaledPositivePair p (W := W) hmatch f hf
  exact @distribution_ne_zero_of_haar (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K w).Completion)
    _ _ _ _ _ _ _ _ _ _ _ _ (ν.map E) p.μ (E.isHaarMeasure_map ν) hμ ρ hsq.isAdmissible f h'

end KPTraceCoverData

/-- Choose the extra component with a positive matching pair at any specified finite place
outside the original family. -/
def KPRadialScaledComponentsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    (r n : ℕ) [NeZero n] [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure] (c : ℤ) {hζ : (primitiveRoots n K).Nonempty}
    (C : KPTraceCoverData hζ (r+1) c)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion),
    (∀ w, Continuous (e w) ∧ Continuous (e w).symm) →
    ∀ {J : Type} [Fintype J] (v : J → Global.FinitePlace K), Function.Injective v →
    ∀ a : ∀ j, C.Component (v j), (∃ j, IsSupercuspidal (a j).π.representation) →
    ∀ w : Global.FinitePlace K, w ∉ Set.range v →
    ∃ (S : KPLinearIndex K r) (d : NumberField.InfinitePlace K → ℝ)
      (g : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1))
      (s : ∀ j, (C.tracePlace (a j)).TwistedModel) (b : C.Component w) (t : (C.tracePlace b).TwistedModel),
      (∀ j x, (g j).val.val x = archLinearPower μC n d j x) ∧
      operatorTrace (kpLinearInfiniteOperator S (g 0)) ≠ 0 ∧ HasUnitaryCentralCharacter S.val ∧
      IsCuspidalRealizationSphericalAtInfinity S.val ∧
      (∀ u ∉ insert w (Set.range v), ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
        ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) u, S.val.realization.localRepresentation u k φ = φ) ∧
      (∀ j, C.RealizedTwist S.val (e (v j)) (a j) (s j)) ∧ C.RealizedTwist S.val (e w) b t ∧ t.χ = 1 ∧
      (C.tracePlace b).HasPositivePair

theorem kpRadialScaledComponents : KPRadialScaledComponentsStatement := by
  intro K _ _ _ _ r n _ _ _ μC _ c hζ C e he J _ v hv a hsc w hw
  let E := fun j => fieldEquiv (r+1) (e (v j)) (he (v j)).1 (he (v j)).2
  let ρ := fun j => (a j).π.representation.comp (E j).toMonoidHom
  have hi (j) : Representation.IsIrreducible (ρ j) :=
    (isIrreducible_comp_continuousMulEquiv_iff (a j).π.representation (E j)).mpr (a j).hi
  have hs (j) :
      letI : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
      haveI : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
        (CompletionPadic.topologicalData (v j)).localField
      IsSquareIntegrable (ρ j) := by
    let : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
    have : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
      (CompletionPadic.topologicalData (v j)).localField
    exact (a j).hs.comp_equiv (E j)
  obtain ⟨j₀, hj₀⟩ := hsc
  have h₀ : IsSupercuspidal (ρ j₀) := isSupercuspidal_comp_fieldEquiv _ _ (he _).1 (he _).2 _ hj₀
  have : CharZero (HeightOneSpectrum.adicAbv K w).Completion :=
    charZero_of_injective_algebraMap (algebraMap K (HeightOneSpectrum.adicAbv K w).Completion).injective
  let := Fintype.ofFinite (rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion)
  obtain ⟨L⟩ := C.exists_twistedSplitting w
  obtain ⟨W,hW,hmatch⟩ := kpScaledPowerMatch (kpFinitePlace_natCast_ne_zero w)
    (KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζ w)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w 0 C.hc C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w) c (.inr rfl) (by
      intro a b
      rw [kpFinitePlaceTwistedCocycle_apply hζ w c C.hc C.ρ]
      exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff w a b) L
  obtain ⟨S,D,d,g,hir,hg,htr,hu,hfix,⟨hsw,hcut⟩,hloc⟩ :=
    kpRadialCutoffGlobalization K r n μC v hv _ ρ hi hs ⟨j₀,h₀⟩ w hw
      (KPScaledCutoff w n (e w) (he w).1 (he w).2 W)
      (kpScaledCutoffs w n (e w) (he w).1 (he w).2 W hW)
  have hinf := kpRadialSpherical K r n μC S d (g 0) (hg 0) htr
  have h (j) : ∃ s, C.RealizedTwist S.val (e (v j)) (a j) s := by
    obtain ⟨χ, hχ, hu', ⟨f⟩⟩ := hloc j
    exact KPTraceCoverData.realizeTwist C S.val D (v j) (e (v j)) (he _).1 (he _).2 (a j) χ hχ hu' f
  choose s hs' using h
  obtain ⟨χ,huni,hχ⟩ := hu
  have ht : ∀ b : rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion,
      kpTraceLocalCharacter w χ (e w) b.val = 1 := by
    apply kpLastPlaceTorsion K r n hζ S.val χ hχ hinf e w
    intro u hne
    by_cases hvu : u ∈ Set.range v
    · obtain ⟨j,rfl⟩ := hvu
      obtain ⟨_,_,_,_,ho,ω,hω,ht',_⟩ := hs' j
      right
      rw [← eq_kpTraceLocalCharacter hχ _ _ ho hω]
      exact ht'
    · exact Or.inl (hfix u (fun hm => hvu (hm.resolve_left hne)))
  obtain ⟨b,t,hb,ht',hp⟩ := C.scaledPositiveComponent S D w (e w) (he w).1 (he w).2 (hir w).1 hsw
    (hir w).2 L W hmatch hcut χ hχ ht
  exact ⟨S,d,g,s,b,t,hg,htr,⟨χ,huni,hχ⟩,hinf,hfix,hs',hb,ht',hp⟩

#check KPRadialScaledComponentsStatement
end Langlands.KazhdanPatterson
