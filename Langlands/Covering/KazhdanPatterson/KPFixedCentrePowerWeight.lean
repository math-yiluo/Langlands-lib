import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerTensor
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTwistedFactor

/-! # Sector weights for tests on regular powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands BaseChange KTheory Global
open scoped NNReal Classical

namespace KPTraceCoverData
set_option maxRecDepth 7000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
local notation "P" => Global.FinitePlace K
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((T) v)
local notation "εᵥ" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "ι" => fun v => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open Langlands.TraceFormula Langlands.Analysis

variable [∀ w, MeasurableSpace (C.datum.localCocycle w).Extension]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  {hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ}
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : Global.FinitePlace K → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]

/-- For all compact pairs realizing the prescribed local traces on `Y`,
with the other averaged factors fixed, the summand weight is a constant
times the product of local traces of the original tests and multipliers. -/
def HasPowerWeight (hδ : IsKPQuotientRightInvariant D C.rationalLift δ)
    (X : Set (Submodule ℂ (Lp ℂ 2 δ))) (j : X) (dg : Measure M) (τ : Measure (Subgroup.center M))
    (Ω : Z →* ℂˣ) (p : ∀ w, Measure (Subgroup.center (B w))) (F : ∀ w, B w → ℂ)
    (Y : Finset P) (S : ∀ v : P, LocalSplitData (projection ((T) v)))
    (π : ∀ v, Representation ℂ ((W) v) (U v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] (_ : ∀ v, IsAdmissible (π v)) (_ : ℂ), Prop := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ hν hπ z
  let u := kpTensorCentralAverages p (kpTraceCoverRestriction D Ω)
  exact ∀ (l : ∀ w, (L) w → ℂ) (y : ∀ w, B w → ℂ) (a b : P → ℂ)
      (f : ∀ v : Y, SchwartzBruhat ((W) v.val)) (s : KPTraceCentralTest Γ) (w : X → ℂ),
    (∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (l (.inl v.val)) (y (.inl v.val))
        (μ v.val) (ν v.val) (a v.val) (b v.val) (f v)) →
    (∀ v ∉ Y, u y (.inl v) = F (.inl v)) → (∀ v, u y (.inr v) = F (.inr v)) →
    (∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → s.ω y = Ω x) → s.μ = τ →
    HasKPSectorWeights hδ X s dg (u y) w →
    w j = (∏ v : Y, b v.val * Character.distribution (ν v.val) (π v.val) (hπ v.val) (f v)) * z

variable [∀ w, BorelSpace (C.datum.localCocycle w).Extension]
  [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [IsFiniteMeasure δ]
  {t : KPTraceCentralTest (kpSplitCentreRationalSubgroup C.datum C.rationalLift)} [t.μ.IsHaarMeasure]
  {F : ∀ w, (C.datum.localCocycle w).Extension → ℂ} {w : X → ℂ}
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}

/-- A single scalar works for all power tests and all realizations of their
trace identities, once the other factors and central measure are fixed. -/
theorem exists_powerWeight (hw : HasKPSectorWeights hδ X t dg F w) (hn : δ ≠ 0)
    (hΩ : Compat χ Ω) (ht : ∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → t.ω y = Ω x)
    (hf : IsKPRestrictedTest (D).liftedLevel (kpTraceCoverRestriction D Ω) F)
    (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (j : X) (Y : Finset P) (S : ∀ v : P, LocalSplitData (projection ((T) v)))
    (π : ∀ v, Representation ℂ ((W) v) (U v))
    (hi : ∀ v, (π v).IsIrreducible) (his : ∀ v, IsKPL2RightTranslationIsotypic δ hδ (π v) ((ι) v) j.val)
    (hg : ∀ v t x, π v (inl ((T) v) t) x = (((εᵥ) v).val t : ℂ) • x) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] (hπ : ∀ v, IsAdmissible (π v)),
      ∃ z, C.HasPowerWeight hδ X j dg t.μ Ω p F Y S π μ ν hπ z := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ hν hπ
  let := discreteTopology_subgroupOf Γ (Subgroup.center M)
  have : ∀ v : P, SecondCountableTopology ((W) v) := fun v => localSplit_secondCountableTopology ((T) v) (S v)
  have : ∀ v, (ν v).IsMulRightInvariant := fun v =>
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
      (kpCover_modularCharacter ((T) v) (S v) (kpFinitePlace_natCast_ne_zero v)) (ν v)
  have hA : ∀ x : rootsOfUnity n K, x ^ n = 1 := fun x => Subtype.ext x.property
  have hp := kpTraceCover_fullProducts D C.rationalLift hσ (Nat.succ_ne_zero r) C.levels C.proj hA C.ε Ω
    hΩ.2.2.2.2.1 hΩ.2.2.2.1 δ hδ hn hΩ.2.1 t ht
  let i : Y ↪ V := ⟨fun v => Sum.inl v.val, Sum.inl_injective.comp Subtype.val_injective⟩
  have hω : ∀ k, Continuous (kpTraceCoverRestriction D Ω k) := fun k =>
    hΩ.2.1.comp ((((D).continuous_localEmbedding C.levels k).comp continuous_subtype_val).subtype_mk _)
  have : ∀ k, (p k).IsMulRightInvariant := by
    intro k
    constructor
    intro z
    have he : (fun y : Subgroup.center (B k) => y * z) = fun y => z * y :=
      funext fun y => Subtype.ext (Subgroup.mem_center_iff.mp z.property y.val)
    rw [he, map_mul_left_eq_self]
  obtain ⟨z,hz⟩ := hw.exists_twisted_factor (Nat.succ_ne_zero r) C.levels C.proj hA hσ hp hf j i
    («G» := fun v : Y => (W) v.val) (U := fun v : Y => U v.val)
    (fun v => C.traceLocalHomeomorph v.val (S v.val)) (fun v => (ι) v.val)
    (fun v => C.traceLocalEquiv_embedding v.val) p hω (fun v => ν v.val) (fun v => π v.val)
    (fun v => hπ v.val) (fun v => hi v.val) (fun v => his v.val)
  refine ⟨z, ?_⟩
  intro l y a b f s w' htr hout hinf hs hst hw'
  choose l' y' hy using htr
  have he : t.ω = s.ω := by
    ext x
    obtain ⟨g,hg'⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) x.val
    have hc := (kpTraceSplit_center_iff D (Nat.succ_ne_zero r) C.levels C.proj hA g).mp
      (hg'.symm ▸ x.property)
    rw [ht ⟨g,hc⟩ x hg', hs ⟨g,hc⟩ x hg']
  have he' : ∀ k ∉ Set.range i, kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) y k = F k := by
    intro k hk
    cases k with
    | inr v => exact hinf v
    | inl v => exact hout v fun hv => hk ⟨⟨v,hv⟩,rfl⟩
  rw [hz y' he hst.symm (fun v => congrArg (centerAverage (p (i v)) (kpTraceCoverRestriction D Ω (i v)))
    (hy v).2.1) he' hw']
  congr 1
  exact Finset.prod_congr rfl (fun v _ => (hy v).2.2.1 (π v.val) (hπ v.val) (hg v.val))

end KPTraceCoverData
end Langlands.KazhdanPatterson
