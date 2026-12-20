import Langlands.Covering.KazhdanPatterson.KPGlobalizeComponents
import Langlands.Covering.KazhdanPatterson.KPRadialGlobalization
import Langlands.Covering.KazhdanPatterson.KPRadialSpherical
import Langlands.Covering.KazhdanPatterson.KPLastPlaceTorsion
import Langlands.JacquetLanglands.CentralCharacterCompatibility

/-! # Simultaneous radial globalization in finite comparison coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain Langlands.Global Langlands.Automorphic Langlands.TraceFormula
open scoped KPTracePlace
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

namespace KPTraceCoverData
variable {c : ℤ} {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  [CompactSpace (AdeleQuotient K)]

private theorem remainingComponent (S : KPLinearIndex K r)
    (D : CuspidalSpectralPresentation.{0, 0} S.val) (w : Place)
    (e : FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : Continuous e) (he' : Continuous e.symm)
    (hi : (D.localComponent w).IsIrreducible)
    (hs : letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
          haveI : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
          IsSquareIntegrable (D.localComponent w).representation)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (hχ : S.val.HasCentralCharacter χ)
    (ht : ∀ b : rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion,
      kpTraceLocalCharacter w χ e b.val = 1) :
    ∃ (a : C.Component w) (s : (C.tracePlace a).TwistedModel),
      C.RealizedTwist S.val e a s ∧ s.χ = 1 ∧ a.ω = kpTraceLocalCharacter w χ e := by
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
  obtain ⟨L⟩ := C.exists_twistedSplitting w
  let a : C.Component w := ⟨L, SmoothRep.of ρ hsq.isAdmissible.1, hsq, hir, ω, hω,
    fun z => (DFunLike.congr_fun hw z.val).trans (ht z)⟩
  let s : (C.tracePlace a).TwistedModel :=
    ⟨a.π, a.hs.isAdmissible, 1, by simp, by simp, fun _ _ => rfl, by
      rw [MonoidHom.one_comp,twist_one]
      exact Representation.Equiv.refl _⟩
  refine ⟨a,s,?_,rfl,hw⟩
  refine ⟨fun _ _ => rfl,hir,hsq,id,ho,ω,hω,a.hω,fun z => ?_⟩
  exact (one_mul (ω z)).symm

end KPTraceCoverData

/-- A spherical-at-infinity source detected by an initial radial kernel, with
one further discrete-series component and integral vectors everywhere else. -/
def KPRadialComponentsStatement : Prop :=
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
      (∀ j, C.RealizedTwist S.val (e (v j)) (a j) (s j)) ∧ C.RealizedTwist S.val (e w) b t ∧ t.χ = 1

theorem kpRadialComponents : KPRadialComponentsStatement := by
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
  obtain ⟨S,D,d,g,hg,htr,hu,hir,hfix,hsw,hloc⟩ :=
    kpRadialGlobalization K r n μC v hv _ ρ hi hs ⟨j₀,h₀⟩ w hw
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
  obtain ⟨b,t,hb,ht',_⟩ := C.remainingComponent S D w (e w) (he w).1 (he w).2 (hir w).1 hsw χ hχ ht
  exact ⟨S,d,g,s,b,t,hg,htr,⟨χ,huni,hχ⟩,hinf,hfix,hs',hb,ht'⟩

end Langlands.KazhdanPatterson
