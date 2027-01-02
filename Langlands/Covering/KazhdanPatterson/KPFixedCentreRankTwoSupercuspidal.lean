import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoEscape
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoNoncuspidal

/-! # Supercuspidal ordinary lifts in escaping one-place sequences -/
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
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "P" => Global.FinitePlace K

variable [CompactSpace (AdeleQuotient K)]
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K 1)
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)

local notation "Tw" => fun v : P => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ C.s C.hs
local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v 0 C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ
private local instance (v : P) : CharZero ((F) v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

/-- A local isotypic model lifts to some ordinary supercuspidal. This
condition is independent of the prescribed cuspidal source. -/
def HasSupercuspidalOrdinaryLift (w : P) (X : A) : Prop :=
  letI := C.topology
  ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
    (ρ : Representation ℂ ((Tw) w).Extension V) (π : Representation ℂ (GeneralLinear 2 ((F) w)) W),
    IsKPL2RightTranslationIsotypic δ hδ ρ ((ι) w) X ∧
    IsKPFinitePlaceLocalLift hζ w 0 C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property ρ π ∧
    GeneralLinear.IsSupercuspidal π

omit [CompactSpace (AdeleQuotient K)] in
theorem HasSupercuspidalOrdinaryLift.elliptic {w : P} {X : A}
    (h : C.HasSupercuspidalOrdinaryLift hδ w X) : letI := C.topology; (Ell) w X := by
  let := C.topology
  obtain ⟨V,W,_,_,_,_,ρ,π,his,⟨R,hr,hl⟩,hs⟩ := h
  exact ⟨V,W,_,_,_,_,ρ,π,his,⟨R,hr,hl⟩,padicSupercuspidalEssentialSquareIntegrability
    (CharZeroLocalField.residueChar ((F) w)) (CharZeroLocalField.padicField ((F) w))
    (CharZeroLocalField.topologicalData ((F) w)) 2 (by decide) W π hl.2.2.1 hs⟩

/-- Restrict an escaping sequence to a tail on which every exceptional
place has a supercuspidal ordinary lift. -/
theorem HasEscapingSingleTypes.supercuspidal [IsFiniteMeasure δ] (hm : KPMetaplecticCorrespondenceStatement)
    {w : P} {𝓑 : Set A} (h : C.HasEscapingSingleTypes hδ Ω e S w 𝓑) :
    C.HasEscapingSingleTypes hδ Ω e S w {X ∈ 𝓑 | C.HasSupercuspidalOrdinaryLift hδ w X} := by
  let := C.topology
  obtain ⟨R,h⟩ := h
  let := R.topology
  have := R.isTopologicalGroup
  have := R.t2Space
  have := R.locallyCompactSpace
  have := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) w).Extension := borel _
  have : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
  obtain ⟨ν,hν,Y,hY,hinj,hvis,hfin⟩ := h
  let hζ' := primitiveRoots_finitePlaceCompletion_nonempty hζ w
  let hn := kpFinitePlace_natCast_ne_zero (n := n) w
  let hA := kpFinitePlace_rootsOfUnity_pow (n := n) w
  let H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w
  let ε := kpFinitePlaceCoefficientCharacter hζ w C.ε.val C.ε.property
  let ω := kpFixedCentreRestriction hζ 0 C.hc C.ρ C.hJ C.s C.hs w Ω
  let κ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w 0 C.hc C.ρ
  let p := kpFinitePlaceKernelCharacter hζ w C.ρ
  have hp := WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ w C.ρ C.hcoeff
  have hps := rankTwoPrincipalSeries_of_metaplectic hm kpGoodRegularSupport
    kpCoverInducedCharacterFormula kpCharacterLocalIntegrability
  have hloc := rankTwoLocalCorrespondence_of_principalSeries kpQuasicuspidalSquareIntegrability hm
    kpStarCharacterDetermination hps
  let T := {k : ℕ | ¬ C.HasSupercuspidalOrdinaryLift hδ w (Y k).val}
  have models (i : T) : ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : AddCommGroup W) (_ : Module ℂ W) (ρ : Representation ℂ ((Tw) w).Extension V)
      (π : Representation ℂ (GeneralLinear 2 ((F) w)) W) (ha : IsAdmissible ρ),
      IsKPCharacterLiftWithCentre hn κ H 0 R ε ω ρ π ∧ ¬ GeneralLinear.IsSupercuspidal π ∧
      Character.distribution ν ρ ha = kpIsotypicCharacter ν hδ ((ι) w) (Y i.val).val := by
    obtain ⟨V,_,_,ρ,ha,hi,his,_,hc,hg,_⟩ := C.exists_fixedCentreComponent w R Ω False
      (fun _ _ _ _ => True) inferInstance (hY i.val).1 (hY i.val).2.1 False.elim
    let L : KPGenuineSmoothRep.{0,0} ((Tw) w) R.topology ε := ⟨SmoothRep.of ρ ha.1,hg⟩
    obtain ⟨W,_,_,π,hl,_⟩ := (hloc ((F) w) n hζ' hn hA H (Or.inr rfl) (C.hc (.inl w)) p hp R ε).1 L hi ha
    exact ⟨V,W,_,_,_,_,ρ,π,ha,⟨hc,hl⟩,fun hs => i.property
      ⟨V,W,_,_,_,_,ρ,π,his,⟨R,C.isHomeomorph_twisted w R,hl⟩,hs⟩,(kpIsotypicCharacter_eq ν ha his hi).symm⟩
  choose V W a b d g ρ π ha hh using models
  have hT : T.Finite := by
    apply Set.finite_coe_iff.mp
    refine @HasKPFiniteNoncuspidalTraces.rankTwo ((F) w) _ _ _ _ n _ _ hζ' hn hA H (Or.inr rfl) 0 (C.hc (.inl w)) p hp R ε ν hν ω T V W a b d g
      ρ π ha (fun i => (hh i).1) (fun i => (hh i).2.1) ?_ ?_
    · intro i
      obtain ⟨t,ht,hne⟩ := hvis i.val
      exact ⟨t,ht,(congrArg (fun χ : Distribution ((Tw) w).Extension => χ t) (hh i).2.2).trans_ne hne⟩
    intro i j he
    change Character.distribution ν (ρ i) (ha i) = Character.distribution ν (ρ j) (ha j) at he
    rw [(hh i).2.2,(hh j).2.2] at he
    exact Subtype.ext (hinj he)
  obtain ⟨N,hN⟩ := hT.bddAbove
  let k := fun m : ℕ => N + 1 + m
  have hk : Function.Injective k := fun _ _ he => Nat.add_left_cancel he
  have hs (m : ℕ) : C.HasSupercuspidalOrdinaryLift hδ w (Y (k m)).val := by
    by_contra hn'
    have hle : k m ≤ N := hN (show k m ∈ T from hn')
    unfold k at hle
    omega
  refine ⟨R,ν,hν,fun m => ⟨(Y (k m)).val,(Y (k m)).property,hs m⟩,fun m => hY (k m),
    hinj.comp hk,fun m => hvis (k m),fun t => ?_⟩
  exact (hfin t).preimage hk.injOn

/-- If the full member is absent, the two sequences can be chosen with
supercuspidal ordinary lifts at their respective exceptional places. -/
theorem lift_or_supercuspidalSequences_rankTwo (hm : KPMetaplecticCorrespondenceStatement)
    (a b w : P)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hsph : IsCuspidalRealizationSphericalAtInfinity S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ 0 C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v))
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    (∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S ∅ X) ∨
      (C.HasEscapingSingleTypes hδ Ω e S b {X ∈ 𝓑 | C.HasSupercuspidalOrdinaryLift hδ b X} ∧
       C.HasEscapingSingleTypes hδ Ω e S w {X ∈ 𝓑 | C.HasSupercuspidalOrdinaryLift hδ w X}) := by
  rcases C.lift_or_escapingSingleTypes_rankTwo hδ Ω e S hm a b w hsplit hsph hχ hΩ hab haw hbw
    he heK hmet hsc hb hw hn hf 𝓑 hB ho hd with h|⟨h₁,h₂⟩
  · exact Or.inl h
  exact Or.inr ⟨h₁.supercuspidal C hδ Ω e S hm,h₂.supercuspidal C hδ Ω e S hm⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
