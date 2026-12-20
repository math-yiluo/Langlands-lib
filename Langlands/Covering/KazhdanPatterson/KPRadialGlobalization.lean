import Langlands.Covering.KazhdanPatterson.KPGlobalRadialTensorTrace
import Langlands.Covering.KazhdanPatterson.KPGlobalTestPresentation
import Langlands.Covering.KazhdanPatterson.KPSimultaneousGlobalization
import Langlands.BaseChange.CommonShintaniLiftTrace
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison
import Langlands.JacquetLanglands.UnitarizableEssentiallySquareIntegrable
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.Classification.GenericEllipticCharacter

/-! # Simultaneous globalization detected by the ordinary radial powers -/
noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.HarmonicAnalysis GlobalizationTensor
open scoped CategoryTheory.MonObj PlaceCompletion Classical

attribute [local instance] globalTestIsAffine globalTestSmooth
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    MeasurableSpace (FiniteLocalGL K n w) := borel _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    BorelSpace (FiniteLocalGL K n w) := ⟨rfl⟩

open DiscreteSeriesSelection Langlands.JacquetLanglands Langlands.GeneralLinear
open Langlands.KazhdanPatterson KPArchRadial
open NumberField (IsTotallyComplex)
open scoped Matrix.Norms.Operator
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false

private theorem discrete_of_elliptic_test
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear (r+1) F) V)
    (hπ : IsAdmissible π) (hu : IsUnitarizable π)
    (hg : ∃ ψ : UnitaryAdditiveCharacter F, Whittaker.IsGeneric ψ r π)
    (f : SchwartzBruhat (GeneralLinear (r+1) F)) (he : ∀ x, f x ≠ 0 → IsRegularElliptic x) :
    letI : MeasurableSpace (GeneralLinear (r+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    ∀ (ν : Measure (GeneralLinear (r+1) F)) [ν.IsHaarMeasure],
      Character.distribution ν π hπ f ≠ 0 → IsSquareIntegrable π := by
  let : MeasurableSpace (GeneralLinear (r+1) F) := borel _
  have : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  intro ν _ hne
  obtain ⟨ψ,hψ⟩ := hg
  have hess : IsEssentiallySquareIntegrable π := by
    by_contra hnot
    have hn : ¬ (CharZeroLocalField.topologicalData F).IsEssentiallySquareIntegrable π :=
      fun h => hnot ((isEssentiallySquareIntegrable_iff_padic (CharZeroLocalField.topologicalData F) π).mpr h)
    have hz (x : GeneralLinear (r+1) F) (hx : f x ≠ 0) : HasCharacterValue π hπ x 0 :=
      padicGenericEllipticCharacterVanishing (CharZeroLocalField.residueChar F)
        (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F) r ψ V π hψ hn x (he x hx)
    exact hne (BaseChange.distribution_eq_zero_of_localValues_zero fun x hx => hz x hx ν)
  exact hess.isSquareIntegrable_of_isUnitarizable (Nat.succ_pos r) hψ.1 hu

/-- Globalize prescribed discrete series with one further discrete component and a
nonzero trace at the initial ordinary radial kernel. -/
def KPRadialGlobalizationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    (r n : ℕ) [NeZero n] [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure]
    {J : Type} [Fintype J] (v : J → FinitePlace K), Function.Injective v →
    ∀ (V : J → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      (ρ : ∀ j, Representation ℂ (FiniteLocalGL K (r + 1) (v j)) (V j)),
      (∀ j, (ρ j).IsIrreducible) → (∀ j,
        letI : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
        haveI : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
          (CompletionPadic.topologicalData (v j)).localField
        IsSquareIntegrable (ρ j)) →
      (∃ j, IsSupercuspidal (ρ j)) →
    ∀ w : FinitePlace K, w ∉ Set.range v →
    ∃ (S : KPLinearIndex K r) (D : CuspidalSpectralPresentation.{0,0} S.val)
      (R : NumberField.InfinitePlace K → ℝ) (a : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1)),
      (∀ j x, (a j).val.val x = archLinearPower μC n R j x) ∧
      operatorTrace (kpLinearInfiniteOperator S (a 0)) ≠ 0 ∧ HasUnitaryCentralCharacter S.val ∧
      (∀ u, (D.localComponent u).IsIrreducible ∧ (D.localComponent u).IsAdmissible) ∧
      (∀ u ∉ insert w (Set.range v), ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
        ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) u, S.val.realization.localRepresentation u k φ = φ) ∧
      (letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
       haveI : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
       IsSquareIntegrable (D.localComponent w).representation) ∧
      ∀ j, ∃ χ : ((v j).adicCompletion K)ˣ →* ℂˣ,
        (∀ t : ((v j).adicCompletion K)ˣ, Valued.v (t : (v j).adicCompletion K) = 1 → χ t = 1) ∧
        (∀ t : ((v j).adicCompletion K)ˣ, ‖(χ t : ℂ)‖ = 1) ∧
        Nonempty ((twist (χ.comp GeneralLinear.determinant) (ρ j)).Equiv
          (D.localComponent (v j)).representation)

theorem kpRadialGlobalization : KPRadialGlobalizationStatement := by
  intro K _ _ _ _ r n _ _ _ μC _ J _ v hv V _ _ ρ hiρ hsρ hsc w hw
  obtain ⟨j₀, hj₀⟩ := hsc
  have hloc : ∀ j, ∃ φ : SchwartzBruhat (FiniteLocalGL K (r + 1) (v j)),
      IsKPSelectionTest (v j) r (ρ j) φ ∧ (j = j₀ → BaseChange.HasVanishingConstantTerms ⇑φ) := by
    intro j
    let : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
    have : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
      (CompletionPadic.topologicalData (v j)).localField
    have ha := (hsρ j).isAdmissible
    by_cases h : j = j₀
    · subst j
      obtain ⟨φ, hφ, hc⟩ := kpSupercuspidalSelection K (v j₀) r (V j₀) (ρ j₀) ha
        (hiρ j₀) (hsρ j₀) hj₀
      exact ⟨φ, hφ, fun _ => hc⟩
    · obtain ⟨φ, hφ⟩ := kpDiscreteSeriesSelection (v j) r (V j) (ρ j) ha (hiρ j) (hsρ j)
      exact ⟨φ, hφ, fun he => False.elim (h he)⟩
  choose f hf hcusp using hloc
  have hext : ∀ w, ∃ φ : SchwartzBruhat (FiniteLocalGL K (r + 1) w),
      ∀ j, ∀ h : w = v j, (h ▸ φ) = f j := by
    intro w
    by_cases hw : w ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hw
      refine ⟨f j, fun k hk => ?_⟩
      obtain rfl := hv hk
      rfl
    · exact ⟨0, fun j h => False.elim (hw ⟨j, h.symm⟩)⟩
  choose Φ hΦ using hext
  have heq (j : J) : Φ (v j) = f j := hΦ (v j) j rfl
  let T := insert w (Finset.univ.image v)
  have hT (u) : u ∈ T ↔ u ∈ insert w (Set.range v) := by simp [T, Set.mem_range]
  have hj (j : J) : v j ∈ T := (hT _).mpr (.inr ⟨j,rfl⟩)
  have hn (j : J) : v j ≠ w := fun he => hw ⟨j,he⟩
  have horb : ∀ u ∈ T, u ≠ w → ∀ᶠ g in nhds (1 : FiniteLocalGL K (r+1) u),
      IsRegularElliptic g → KPMatrixOrbitalNonvanishing u (Φ u) g := by
    intro u hu hne
    obtain ⟨j,rfl⟩ := ((hT u).mp hu).resolve_left hne
    rw [heq]
    exact (hf j).2.2
  have hc₀ : BaseChange.HasVanishingConstantTerms ⇑(Φ (v j₀)) := by
    rw [heq]
    exact hcusp _ rfl
  obtain ⟨R,a,F,ha,hF,hFw,ht⟩ := kpGlobalRadialTensorTrace K r n μC T Φ (v j₀) w
    (hj j₀) (Finset.mem_insert_self _ _) (hn j₀) hc₀ horb Set.univ Filter.univ_mem
  obtain ⟨S,D,hD,hS,htr,hfix,hdist⟩ := kpGlobalTestPresentation K r T F (a 0) ht
  refine ⟨S,D,R,a,ha,htr,hS,hD,fun u hu => hfix u (mt (hT u).mp hu),?_,?_⟩
  · let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
    have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
    have : CharZero (w.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
    obtain ⟨ν,hν,hne⟩ := hdist w (Finset.mem_insert_self _ _)
    exact discrete_of_elliptic_test (D.localComponent w).representation (hD w).2
      (cuspidalUnitaryLocalUnitarity K r S.val hS D w (hD w).1 (hD w).2)
      (D.exists_generic_at_completion hS w (hD w).1 (hD w).2) (F w)
      (fun x hx => (hFw x (subset_tsupport _ hx)).2) ν hne
  intro j
  obtain ⟨ν,hν,hne⟩ := hdist (v j) (hj j)
  rw [hF _ (hn j),heq] at hne
  have hunit := cuspidalUnitaryLocalUnitarity K r S.val hS D (v j) (hD _).1 (hD _).2
  have hgen := D.exists_generic_at_completion hS (v j) (hD _).1 (hD _).2
  exact (hf j).2.1 _ (D.localComponent (v j)).representation (hD _).2 (hD _).1 hunit hgen ν hne

#check KPRadialGlobalizationStatement
end Langlands.TraceFormula
