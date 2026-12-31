import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelNegative
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePairedCriterion

/-! # Fixed-centre paired bounds in the discrete spectrum -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
open KTheory Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
local notation "P" => Global.FinitePlace K
local notation "Tw" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "L" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion
private local instance (v : P) : CharZero ((F) v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

omit [CompactSpace (AdeleQuotient K)] in
/-- All the isotypic distributions of subspaces with the prescribed central
action admit simultaneous integral tests on the elliptic power locus. -/
theorem isotypic_integral_span (v : P) (R : LocalSplitData (projection ((Tw) v)))
    {I : Type} (X : I → A) (hX : ∀ k, HasKPCentralAction δ hδ Ω (X k)) :
    letI := R.topology
    letI := R.isTopologicalGroup
    letI := R.t2Space
    letI := R.locallyCompactSpace
    letI := R.totallyDisconnectedSpace
    letI : MeasurableSpace ((Tw) v).Extension := borel _
    haveI : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
    ∀ (μ : Measure ((Tw) v).Extension) [μ.IsHaarMeasure],
      HasKPIntegralSpan (kpEllipticPowerLocus ((Tw) v)) (fun k => kpIsotypicCharacter μ hδ ((ι) v) (X k)) := by
  let := R.topology
  let := R.isTopologicalGroup
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) v).Extension := borel _
  have : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
  intro μ _
  apply hasKPIntegralSpan_of_fixedCentre ((Tw) v) R (kpFinitePlace_natCast_ne_zero v) (Nat.succ_pos r)
    (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω) μ
  intro k hk
  obtain ⟨V,_,_,π,hπ,ht,hi⟩ := exists_isotypic_of_character_ne_zero μ hk
  exact ⟨V,_,_,π,hπ,(hX k).finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v ht hi,
    kpIsotypicCharacter_eq μ hπ ht hi⟩

/-- Single and double failures in a common family satisfy the rational
restricted identities and the two bounds with dimension weights. -/
def HasPairedBounds (b w : P) (𝓑 : Set A) : Prop :=
  ∃ (I : Type) (X : I → 𝓑) (B W J : Set I),
    (∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i).val ∧
      HasKPCentralAction δ hδ Ω (X i).val) ∧
    (∀ i ∈ B, C.LiftsOutside e S hδ {b} (X i).val ∧ ¬ (L) b (X i).val) ∧
    (∀ i ∈ W, C.LiftsOutside e S hδ {w} (X i).val ∧ ¬ (L) w (X i).val) ∧
    (∀ i ∈ J, C.LiftsOutside e S hδ {b,w} (X i).val ∧ ¬ (L) b (X i).val ∧ ¬ (L) w (X i).val) ∧
    ∃ i ∈ B, C.HasExactExceptions hδ Ω e S {b} (X i).val ∧
    ∃ j ∈ W, C.HasExactExceptions hδ Ω e S {w} (X j).val ∧
    ∃ R : LocalSplitData (projection ((Tw) b)), ∃ R' : LocalSplitData (projection ((Tw) w)),
      letI := R.topology
      letI := R.isTopologicalGroup
      letI := R.t2Space
      letI := R.locallyCompactSpace
      letI := R.totallyDisconnectedSpace
      letI : MeasurableSpace ((Tw) b).Extension := borel _
      haveI : BorelSpace ((Tw) b).Extension := ⟨rfl⟩
      letI := R'.topology
      letI := R'.isTopologicalGroup
      letI := R'.t2Space
      letI := R'.locallyCompactSpace
      letI := R'.totallyDisconnectedSpace
      letI : MeasurableSpace ((Tw) w).Extension := borel _
      haveI : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
      ∃ (μ : Measure ((Tw) b).Extension) (_ : μ.IsHaarMeasure)
        (ν : Measure ((Tw) w).Extension) (_ : ν.IsHaarMeasure),
      let χ := fun k => kpIsotypicCharacter μ hδ ((ι) b) (X k).val
      let ψ := fun k => kpIsotypicCharacter ν hδ ((ι) w) (X k).val
      let U := kpEllipticPowerLocus ((Tw) b)
      let L' := kpEllipticPowerLocus ((Tw) w)
      (∃ z : ℚ, z ≠ 0 ∧ HasKPPairedScalar U L' (χ j) (ψ i) χ ψ B W J (z : ℂ)) ∧
        HasKPLevelBounds ν U χ j ψ W J ∧ HasKPLevelBounds μ L' ψ i χ B J

/-- Passing to dimension weights uses the mixed identities in both orders.
The rational scalar comes from an integral test at `b` alone. -/
theorem HasPairedCancellation.bounds {b w : P} {𝓑 : Set A}
    (h : C.HasPairedCancellation hδ Ω e S b w 𝓑) : C.HasPairedBounds hδ Ω e S b w 𝓑 := by
  obtain ⟨I,X,B,W,J,hX,hB,hW,hJ,i,hi,hei,j,hj,hej,R,R',h⟩ := h
  let := R.topology
  let := R.isTopologicalGroup
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) b).Extension := borel _
  have : BorelSpace ((Tw) b).Extension := ⟨rfl⟩
  let := R'.topology
  let := R'.isTopologicalGroup
  let := R'.t2Space
  let := R'.locallyCompactSpace
  let := R'.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) w).Extension := borel _
  have : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
  obtain ⟨μ,hμ,ν,hν,hp⟩ := h
  let χ := fun k => kpIsotypicCharacter μ hδ ((ι) b) (X k).val
  let ψ := fun k => kpIsotypicCharacter ν hδ ((ι) w) (X k).val
  have hu := C.isotypic_integral_span hδ Ω b R (fun k => (X k).val) (fun k => (hX k).2) μ
  have hl := C.isotypic_integral_span hδ Ω w R' (fun k => (X k).val) (fun k => (hX k).2) ν
  have hp' : HasKPPairedTrace (kpEllipticPowerLocus ((Tw) w)) (kpEllipticPowerLocus ((Tw) b))
      (ψ i) (χ j) ψ χ W B J := ⟨hp.2,hp.1⟩
  refine ⟨I,X,B,W,J,hX,hB,hW,hJ,i,hi,hei,j,hj,hej,R,R',μ,hμ,ν,hν,
    hp.rational_scalar hu,hp.level_bounds ν ?_ hu,hp'.level_bounds μ ?_ hl⟩
  · intro k hk
    obtain ⟨V,_,_,π,hπ,ht,hir⟩ := exists_isotypic_of_character_ne_zero ν hk
    exact ⟨V,_,_,π,hπ,hir,kpIsotypicCharacter_eq ν hπ ht hir⟩
  · intro k hk
    obtain ⟨V,_,_,π,hπ,ht,hir⟩ := exists_isotypic_of_character_ne_zero μ hk
    exact ⟨V,_,_,π,hπ,hir,kpIsotypicCharacter_eq μ hπ ht hir⟩

/-- Uniqueness forbids the witness matching away from `w`. -/
theorem HasUniqueFiniteLift.no_pairedBounds {a b w : P} {𝓑 : Set A}
    (h : C.HasUniqueFiniteLift hδ e S Ω a b) (haw : w ≠ a) (hbw : b ≠ w)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S) :
    ¬ C.HasPairedBounds hδ Ω e S b w 𝓑 := by
  obtain ⟨Y,_,_,hl,hu⟩ := h
  rintro ⟨I,X,B,W,J,_,_,_,_,_,_,_,j,_,⟨hj,hz,ho,hn⟩,_⟩
  have la := ho ⟨a,fun h' => haw (Finset.mem_singleton.mp h').symm⟩
  have lb := ho ⟨b,fun h' => hbw (Finset.mem_singleton.mp h')⟩
  have he := hu (X j).val hj hz (LiftsOutside.eventually C e S hδ ho)
    (C.elliptic_of_auxiliary_lift a hδ e S ha la) (C.elliptic_of_auxiliary_lift b hδ e S hb lb)
  exact (hn w (Finset.mem_singleton_self _)).1 (he.symm ▸ hl w)

/-- At these three places the nonexistence of a family with the two
arithmetic bounds suffices, together with isolation, for uniqueness. -/
theorem uniqueFiniteLift_iff_pairedBounds (a b w : P) (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hpw : C.HasMatchedSourcePowers ⟨S,hsplit⟩)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hl : C.HasFiniteCharacterLifts e S Ω)
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S) (hm : C.HasSwitchingTransfer ⟨S,hsplit⟩ a b w)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔
      ∃ 𝓑 : Set A, (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) ∧
        𝓑.Pairwise (fun X Y => X ⟂ Y) ∧ (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) ∧
        C.HasLiftIsolation hδ Ω e S a b 𝓑 ∧ ¬ C.HasPairedBounds hδ Ω e S b w 𝓑 := by
  have equiv := C.uniqueFiniteLift_iff_pairedControl hδ Ω e S a b w hr hsplit hpw hχ hΩ hab haw hbw
    he heK hl hsc ha hb hw hm hn hf
  constructor
  · intro hu
    obtain ⟨𝓑,hB,ho,hd,hi,_⟩ := equiv.mp hu
    exact ⟨𝓑,hB,ho,hd,hi,hu.no_pairedBounds C hδ Ω e S haw hbw ha hb⟩
  rintro ⟨𝓑,hB,ho,hd,hi,hctrl⟩
  exact equiv.mpr ⟨𝓑,hB,ho,hd,hi,fun h => hctrl (h.bounds C hδ Ω e S)⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
