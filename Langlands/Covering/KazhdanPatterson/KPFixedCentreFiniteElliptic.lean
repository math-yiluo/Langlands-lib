import Langlands.Covering.KazhdanPatterson.KPFixedCentreThreeMembers
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticPair

/-! # Avoiding a finite family of elliptic characters -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option Elab.async false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory GeneralLinear Hecke HarmonicAnalysis HarmonicAnalysis.Distribution
open JacquetLanglands BaseChange KTheory Global
open scoped Classical _root_.InnerProductSpace
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "W" => (T).Extension
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
local notation "P" => Global.FinitePlace K
local notation "Ell" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
local notation "jᵥ" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
open NormalizedTwoCocycle.Extension (projection)

/-- Every member has a square-integrable ordinary lift at this place,
and only finitely many isotypic characters occur for each Haar measure. -/
def HasFiniteEllipticTypes (B : Set A) : Prop :=
  (∀ X ∈ B, (Ell) v δ hδ X) ∧
  ∀ R : LocalSplitData (projection (T)),
    letI := R.topology
    haveI := R.isTopologicalGroup
    haveI := R.t2Space
    haveI := R.locallyCompactSpace
    haveI := R.totallyDisconnectedSpace
    letI : MeasurableSpace W := borel _
    haveI : BorelSpace W := ⟨rfl⟩
    ∀ (ν : Measure W) [ν.IsHaarMeasure], (kpIsotypicCharacter ν hδ jᵥ '' B).Finite

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "L" => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S

/-- One elliptic test detects the target and simultaneously annihilates
all members of a family with finitely many elliptic types missing it. -/
theorem HasFiniteEllipticTypes.avoiding (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    {B : Set A} (hB : C.HasFiniteEllipticTypes v hδ B)
    (hb : ∀ X ∈ B, HasKPCentralAction δ hδ Ω X ∧ ¬ (L) X)
    (R : LocalSplitData (projection (T))) {V₀ U₀ : Type}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup U₀] [Module ℂ U₀]
    (ρ₀ : Representation ℂ W V₀) (π₀ : Representation ℂ G U₀)
    (ht : C.IsFixedCentreTarget v e S R Ω ρ₀ π₀) (hs : IsEssentiallySquareIntegrable π₀) :
    letI := R.topology
    haveI := R.isTopologicalGroup
    haveI := R.t2Space
    haveI := R.locallyCompactSpace
    haveI := R.totallyDisconnectedSpace
    letI : MeasurableSpace W := borel _
    haveI : BorelSpace W := ⟨rfl⟩
    ∀ (ν : Measure W) [ν.IsHaarMeasure], ∃ f : SchwartzBruhat W,
      Function.support f ⊆ kpEllipticPowerLocus (T) ∧
      Character.distribution ν ρ₀ ht.2.2.2.2.2.choose f ≠ 0 ∧
      ∀ X ∈ B, kpIsotypicCharacter ν hδ jᵥ X f = 0 := by
  let := R.topology
  have := R.isTopologicalGroup
  have := R.t2Space
  have := R.locallyCompactSpace
  have := R.totallyDisconnectedSpace
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  intro ν hν
  let χ := kpIsotypicCharacter ν hδ jᵥ
  let J := χ '' B
  have hJ : J.Finite := hB.2 R ν
  let : Fintype J := hJ.fintype
  let ω := kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω
  have models (i : Option J) : ∃ (V U : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : AddCommGroup U) (_ : Module ℂ U) (ρ : Representation ℂ W V) (π : Representation ℂ G U)
      (ha : IsAdmissible ρ),
      IsKPCharacterLiftWithCentre (hn) (κ) (H) c R (εᵥ) ω ρ π ∧ IsEssentiallySquareIntegrable π ∧
      (i = none → Nonempty (ρ.Equiv ρ₀)) ∧ ∀ x : J, i = some x →
        Character.distribution ν ρ ha = x.val ∧ ¬ Nonempty (ρ.Equiv ρ₀) := by
    cases i with
    | none =>
      exact ⟨V₀,U₀,_,_,_,_,ρ₀,π₀,ht.2.2.2.2.2.choose,ht.2,hs,
        fun _ => ⟨Representation.Equiv.refl _⟩,fun _ h => nomatch h⟩
    | some x =>
      obtain ⟨X,hx,he⟩ := x.property
      obtain ⟨V,U,_,_,_,_,ρ,π,his,⟨D',hd,hl⟩,hsq⟩ := hB.1 X hx
      have h := hl.change_split (D' := R) (kpLocalTopology_eq hd (C.isHomeomorph_twisted v R))
      have ha : IsAdmissible ρ := h.2.2.2.choose
      have hc := (hb X hx).1.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v his h.1
      refine ⟨V,U,_,_,_,_,ρ,π,ha,⟨hc,h⟩,hsq,(fun h => nomatch h),?_⟩
      intro y hy
      obtain rfl := Option.some.inj hy
      exact ⟨(kpIsotypicCharacter_eq ν ha his h.1).symm.trans he,
        fun heq => (hb X hx).2 ((C.globalLift_iff_target_equiv v e S R Ω ρ₀ π₀ ht ρ
          (hb X hx).1 ha h.1 his).mpr heq)⟩
  choose V U gV mV gU mU ρ π ha hm using models
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := LocalFieldTopology.t2Space F
  let := Fintype.ofFinite (rootsOfUnity n F)
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let : MeasurableSpace (Subgroup.center W) := borel _
  have hzB : BorelSpace (Subgroup.center W) := ⟨rfl⟩
  have hu' (z) : ‖(ω z : ℂ)‖ = 1 := hu ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
    hζ c C.hc C.ρ C.hJ C.s C.hs v z⟩
  obtain ⟨μ,hμ,_,_,hall⟩ := @exists_kpEllipticIndicatorPair F _ _ _ _ _ (r+1) n _ _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hn
    (kpFinitePlace_rootsOfUnity_pow v) H (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    R _ _ (borel (Subgroup.center W)) hzB (Measure.haar : Measure Fˣ) _ ν hν εᵥ
  obtain ⟨l,f,_,hf,_,_,he,hh⟩ := hall ω hu' ρ π ha (fun i => (hm i).2.1.isAdmissible)
    (fun i => (hm i).1) (fun i => (hm i).2.1) none Set.univ
    ⟨Finset.univ,fun i _ => ⟨i,Finset.mem_univ _,⟨Representation.Equiv.refl _⟩⟩⟩
  obtain ⟨u⟩ := (hm none).2.2.1 rfl
  refine ⟨f,hf,?_,?_⟩
  · rw [← Character.distribution_eq_of_equivariant ν (ρ none) (ha none) ρ₀ ht.2.2.2.2.2.choose
      u.toLinearEquiv (fun g x => LinearMap.congr_fun (u.isIntertwining' g) x)]
    refine (he none).trans_ne (mul_ne_zero (kpTraceTransferFactor_ne_zero («F» := F) (n := n) (r+1) c)
      ((hh none (Set.mem_univ _)).trans_ne ?_))
    rw [ite_eq_left ⟨Representation.Equiv.refl _⟩]
    exact one_ne_zero
  · intro X hx
    let x : J := ⟨χ X, X, hx, rfl⟩
    obtain ⟨hx',hne⟩ := (hm (some x)).2.2.2 x rfl
    have hne' : ¬ Nonempty ((ρ (some x)).Equiv (ρ none)) := fun ⟨w⟩ => hne ⟨w.trans u⟩
    change x.val f = 0
    rw [← hx']
    refine (he (some x)).trans ?_
    rw [hh _ (Set.mem_univ _)]
    split
    · rename_i h
      exact (hne' h).elim
    exact mul_zero _

end Langlands.KazhdanPatterson.KPTraceCoverData
