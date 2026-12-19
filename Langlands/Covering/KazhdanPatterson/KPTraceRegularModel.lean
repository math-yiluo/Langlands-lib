import Langlands.Covering.KazhdanPatterson.KPTraceRegularLinearWeight
import Langlands.Covering.KazhdanPatterson.KPTraceRemoveSection
import Langlands.Covering.KazhdanPatterson.KPFiniteIntegralTransport
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases

/-! # Regular projections for finite components of cuspidal realizations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open NumberField IsDedekindDomain Global Automorphic TraceFormula GlobalClassFieldTheory.Reciprocity
open CompletionPadic Unramified _root_.MeasureTheory FiniteAdelicGL Correspondence
open NormalizedTwoCocycle.Extension (projection)
open scoped KPTracePlace
open private coprime_residueChar_of_abs_eq_one from Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases
open private Langlands.Automorphic.CuspidalSpectralPresentation.fixed_transfer from
  Langlands.Covering.KazhdanPatterson.KPLinearFixedSupport
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty}

private theorem cocycle_eq {G A : Type} [Group G] [CommGroup A] {σ τ : CentralTwoCocycle G A}
    (h : ∀ g k, σ (g,k) = τ (g,k)) : σ = τ := by
  cases σ
  cases τ
  congr 1
  funext ⟨g,k⟩
  exact h g k

namespace KPTraceCoverData
variable (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)

/-- Only the splitting of this component determines the regular test coordinates. -/
theorem normalizedComponent (hr : 0 < r) (hv : HeightOneSpectrum.adicAbv K v (n : K) = 1) :
    ∃ a : C.Component v, IsKPNormalizedIntegralSplitData (C.tracePlace a).G (C.tracePlace a).D (C.tracePlace a).hn := by
  have hσ : kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ =
      WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c C.hc C.ρ := by
    apply cocycle_eq
    intro g h
    exact kpFinitePlaceTwistedCocycle_apply hζ v c C.hc C.ρ g h
  have h : ∃ D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)),
      IsKPNormalizedIntegralSplitData (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ) D
        (kpFinitePlace_natCast_ne_zero v) := by
    rw [hσ]
    obtain ⟨D,hD,_⟩ := exists_kpFinitePlaceNormalizedIntegralSplitData hζ v c C.hc C.ρ C.hJ C.s C.hs
      hv (by omega) C.hcoeff
    exact ⟨D,hD⟩
  obtain ⟨D,hD⟩ := h
  obtain ⟨a,_⟩ := C.exists_trivial_component v hr
  exact ⟨{a with D := D},hD⟩

variable [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)

private local instance (p : Global.FinitePlace K) (m : ℕ) : TopologicalSpace (FiniteLocalGL K m p) :=
  (padicField p).canonicalGeneralLinearTopology m
attribute [local instance high] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

private theorem localObject_fixed (h : ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
    ∀ k ∈ localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ) :
    fixedVectors (kpLinearLocalObject S v).obj.representation (sphericalSubgroup (padicField v) r) ≠ ⊥ := by
  obtain ⟨φ,hφ,hi⟩ := h
  have h' : fixedVectors (S.val.realization.localRepresentation v)
      (sphericalSubgroup (padicField v) r) ≠ ⊥ := by
    rw [← localIntegral_eq_sphericalSubgroup K v r]
    intro he
    apply hφ
    apply he.le
    exact fun k => hi k.val k.property
  exact @Langlands.Automorphic.CuspidalSpectralPresentation.fixed_transfer
    (FiniteLocalGL K (r+1) v) _ _ _ (CuspidalSpectralPresentation.associatedSpectrumLocalTopology (r := r) v)
    (CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup (r := r) v)
    (CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace (r := r) v)
    (CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace (r := r) v)
    _ _ _ _ (sphericalHaar (padicField v) r) (sphericalHaar_isHaar (padicField v) r) _ _
    (kpLinearLocalObject S v).property.2.1
    (S.val.realization.localRepresentation_isSmooth_canonical v) (sphericalOpenSubgroup (padicField v) r)
    (sphericalOpenSubgroup_isCompact (padicField v) r) (kpLinearLocalObject_component S v).2 h'

def RegularModelStatement : Prop :=
  0 < r → HeightOneSpectrum.adicAbv K v (n : K) = 1 →
  ∃ a : C.Component v, ∀ T : KPLinearIndex K r,
    (∃ φ : T.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ localIntegral K (r+1) v, T.val.realization.localRepresentation v k φ = φ) →
    (C.tracePlace a).HasRegularProjection (C.modelWeight T a)

theorem regularModel : C.RegularModelStatement v := by
  intro hr hv
  obtain ⟨a,hD⟩ := C.normalizedComponent v hr hv
  refine ⟨a, fun T hT => ?_⟩
  have hn := kpFiniteAuxiliary_abs v hv
  exact (C.tracePlace a).symbolProjection hD (coprime_residueChar_of_abs_eq_one hn) hn _
    (padicField v) (kpTraceCompletion v) (kpLinearPadicContinuous v _ kpTraceCompletion.continuous)
    (kpLinearPadicContinuous_symm v _ kpTraceCompletion.continuous) (kpLinearLocalObject T v)
    (localObject_fixed v T hT)

end KPTraceCoverData
end Langlands.KazhdanPatterson
