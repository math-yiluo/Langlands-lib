import Langlands.Covering.KazhdanPatterson.KPGlobalSummand
import Langlands.Covering.KazhdanPatterson.KPSupercuspidalSelection
import Langlands.Automorphic.CuspidalUnitaryLocalUnitarityProof
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.Global.RankinSelberg.ArchimedeanDeterminantProducts

/-! # Globalizing a finite family of discrete series with one supercuspidal -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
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

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

open DiscreteSeriesSelection Langlands.JacquetLanglands Langlands.GeneralLinear
open scoped NNReal

set_option backward.isDefEq.respectTransparency false in
private theorem kpSelection_det_norm {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (r : ℕ) (g : FiniteLocalGL K (r + 1) v) :
    letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    determinantNorm (v.adicCompletion K) (r + 1) g = 1 → ‖g.val.det‖ = 1 := by
  intro h
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  have he : (CompletionPadic.padicField v).canonicalTopologicalData.normalizedAbs g.val.det =
      (CompletionPadic.topologicalData v).normalizedAbs g.val.det := by
    rw [PadicField.TopologicalData.normalizedAbs_eq_canonicalNorm_pow_degree,
      PadicField.TopologicalData.normalizedAbs_eq_canonicalNorm_pow_degree]
  rw [← RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm K v, he,
    ← (CompletionPadic.topologicalData v).residueNormalizedAbsoluteValue_eq_normalizedAbs]
  exact (determinantNorm_coe (v.adicCompletion K) (r + 1) g).symm.trans
    (congrArg (fun u : ℝ≥0ˣ => ((u : ℝ≥0) : ℝ)) h)

/-- Realize a finite collection of discrete series up to unramified unitary
twists, with full integral invariants away from the prescribed places. -/
def KPSimultaneousGlobalizationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
    {J : Type} [Fintype J] (v : J → FinitePlace K), Function.Injective v →
    ∀ (V : J → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      (ρ : ∀ j, Representation ℂ (FiniteLocalGL K (r + 1) (v j)) (V j)),
      (∀ j, (ρ j).IsIrreducible) → (∀ j,
        letI : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
        haveI : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
          (CompletionPadic.topologicalData (v j)).localField
        IsSquareIntegrable (ρ j)) →
      (∃ j, IsSupercuspidal (ρ j)) →
    ∃ (R : CuspidalOperatorRealization K r) (D : CuspidalSpectralPresentation.{0, 0} R),
      (∀ w, (D.localComponent w).IsIrreducible ∧ (D.localComponent w).IsAdmissible) ∧
      HasUnitaryCentralCharacter R ∧ CuspidalPairPoles.IsTrivialOnSplitCentre R ∧
      (∀ w ∉ Set.range v, ∃ φ : R.realization.Space, φ ≠ 0 ∧
        ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) w, R.realization.localRepresentation w k φ = φ) ∧
      ∀ j, ∃ χ : ((v j).adicCompletion K)ˣ →* ℂˣ,
        (∀ t : ((v j).adicCompletion K)ˣ, Valued.v (t : (v j).adicCompletion K) = 1 → χ t = 1) ∧
        (∀ t : ((v j).adicCompletion K)ˣ, ‖(χ t : ℂ)‖ = 1) ∧
        Nonempty ((twist (χ.comp GeneralLinear.determinant) (ρ j)).Equiv
          (D.localComponent (v j)).representation)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem kpSimultaneousGlobalization : KPSimultaneousGlobalizationStatement := by
  intro K _ _ _ r J _ v hv V _ _ ρ hiρ hsρ hsc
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
  let S := Finset.univ.image v
  have hS (w) : w ∈ S ↔ w ∈ Set.range v := by simp [S, Set.mem_range]
  have hdet : ∀ w ∈ S, ∀ g, Φ w g ≠ 0 → ‖g.val.det‖ = 1 := by
    intro w hw g hg
    obtain ⟨j, rfl⟩ := (hS w).mp hw
    rw [heq] at hg
    exact kpSelection_det_norm (v j) r g ((hf j).1 g hg)
  have horb : ∀ w ∈ S, ∀ᶠ g in nhds (1 : FiniteLocalGL K (r + 1) w),
      IsRegularElliptic g → KPMatrixOrbitalNonvanishing w (Φ w) g := by
    intro w hw
    obtain ⟨j, rfl⟩ := (hS w).mp hw
    rw [heq]
    exact (hf j).2.2
  have hc₀ : BaseChange.HasVanishingConstantTerms ⇑(Φ (v j₀)) := by
    rw [heq]
    exact hcusp _ rfl
  let T := Gm (Spec (CommRingCat.of K))
  let i : T.toGrp ⟶ GLₙ := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
  have hG := GroupScheme.isConnectedReductive_generalLinear K (Fin (r + 1))
  let : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) K
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant :=
    normOneHaarRightInvariant K GLₙ hG.smooth hG.connectedSpace
  let e := splitTorus.gmIso (Spec (CommRingCat.of K))
  have hc : IsCentral i := hs.isCentralSplitTorus.2
  obtain ⟨a, hint, htc, hcus, htr⟩ := kpGlobalTensorTrace K (r + 1) (Nat.succ_pos r)
    parabolicDynamic hG T i hi PUnit e hc S Φ (v j₀) ((hS _).mpr ⟨j₀, rfl⟩) hc₀ hdet horb
  obtain ⟨R, D, hD, hR, hsplit, hfix, hdist⟩ :=
    kpGlobalSummand K r S Φ a ⟨hint, htc, hcus, htr⟩
  refine ⟨R, D, hD, hR, hsplit, fun w hw => hfix w (mt (hS w).mp hw), ?_⟩
  intro j
  obtain ⟨ν, hν, hne⟩ := hdist (v j) ((hS _).mpr ⟨j, rfl⟩)
  rw [heq] at hne
  have hunit := cuspidalUnitaryLocalUnitarity K r R hR D (v j) (hD _).1 (hD _).2
  have hgen := D.exists_generic_at_completion hR (v j) (hD _).1 (hD _).2
  exact (hf j).2.1 _ (D.localComponent (v j)).representation (hD _).2 (hD _).1 hunit hgen ν hne

end Langlands.TraceFormula
