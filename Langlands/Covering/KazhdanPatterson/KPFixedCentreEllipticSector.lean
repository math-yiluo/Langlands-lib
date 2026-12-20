import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticFactor
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSelectingFactor

/-! # Elliptic character values in a nonzero sector summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands BaseChange KTheory Global
open scoped NNReal Classical

open QuotientIntegration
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

/-- A model of the local component in the prescribed central sector has a
nonzero character value on a normalized lift of a regular elliptic power. -/
def HasEllipticStarComponent (v : P) (Ω : Z →* ℂˣ)
    {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant D C.rationalLift δ) (J : Submodule ℂ (Lp ℂ 2 δ)) : Prop :=
  ∃ (S : LocalSplitData (projection ((T) v))) (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E)
    (τ : Representation ℂ ((W) v) E),
    letI := S.topology
    haveI := S.isTopologicalGroup
    haveI := S.t2Space
    haveI := S.locallyCompactSpace
    haveI := S.totallyDisconnectedSpace
    ∃ h : C.IsSectorModel v S Ω hδ J τ,
      HasKPEllipticStarValue (kpFinitePlace_natCast_ne_zero v)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c τ h.1


variable [∀ w, MeasurableSpace (C.datum.localCocycle w).Extension]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  {hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ}
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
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

/-- A nonzero summand has elliptic character wherever the test uses an elliptic power factor. -/
theorem IsEllipticPowerFactor.starComponent (hw : HasKPSectorWeights hδ X t dg F w) (hn : δ ≠ 0)
    (hΩ : Compat χ Ω) (ht : ∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → t.ω y = Ω x)
    (hf : IsKPRestrictedTest (D).liftedLevel (kpTraceCoverRestriction D Ω) F)
    (j : X) (hj : w j ≠ 0) (hd : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val j.val)
    (hz : HasKPCentralAction δ hδ Ω j.val) (v : P)
    (hs : C.IsEllipticPowerFactor v Ω (F (.inl v))) : C.HasEllipticStarComponent v Ω hδ j.val := by
  have hcan : (inferInstance : MeasurableSpace (Subgroup.center (B (.inl v)))) = borel _ :=
    BorelSpace.measurable_eq
  obtain ⟨S,mp,hmp,p,hp,μ,hμ,u,y,s,hu,he,htr⟩ := hs
  have hm := hmp.measurable_eq.trans hcan.symm
  subst mp
  obtain ⟨E,_,_,τ,ha,hi,his,huni,hc,hg,_⟩ := C.exists_fixedCentreComponent v S Ω False
    (fun _ _ _ _ => True) inferInstance hd hz False.elim
  let := S.topology
  have := S.isTopologicalGroup
  have := S.t2Space
  have := S.locallyCompactSpace
  have := S.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology ((T) v) S
  let : MeasurableSpace ((W) v) := borel _
  have : BorelSpace ((W) v) := ⟨rfl⟩
  let d := C.traceLocalHomeomorph v S
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter ((T) v) S (kpFinitePlace_natCast_ne_zero v)) μ
  have : T2Space (B (.inl v)) := d.toHomeomorph.isEmbedding.t2Space
  have : LocallyCompactSpace (B (.inl v)) := d.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology (B (.inl v)) := d.toHomeomorph.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace (B (.inl v)) := d.toHomeomorph.symm.totallyDisconnectedSpace
  have : p.IsMulRightInvariant := by
    constructor
    intro z
    have hcomm : (fun x : Subgroup.center (B (.inl v)) => x * z) = fun x => z * x :=
      funext fun x => Subtype.ext (Subgroup.mem_center_iff.mp z.property x.val)
    rw [hcomm, map_mul_left_eq_self]
  let := discreteTopology_subgroupOf Γ (Subgroup.center M)
  have hA : ∀ x : rootsOfUnity n K, x ^ n = 1 := fun x => Subtype.ext x.property
  have hp := kpTraceCover_fullProducts D C.rationalLift hσ (Nat.succ_ne_zero r) C.levels C.proj hA C.ε Ω
    hΩ.2.2.2.2.1 hΩ.2.2.2.1 δ hδ hn hΩ.2.1 t ht
  have hω : Continuous (kpTraceCoverRestriction D Ω (.inl v)) :=
    hΩ.2.1.comp ((((D).continuous_localEmbedding C.levels (.inl v)).comp continuous_subtype_val).subtype_mk _)
  have hne := hw.nonzero_twisted (Nat.succ_ne_zero r) C.levels C.proj hA hσ hp hf j hj
    (.inl v) d ((ι) v) (C.traceLocalEquiv_embedding v) μ p hω y ha hi his he
  rw [htr τ ha hg] at hne
  have hne' := (mul_ne_zero_iff.mp hne).2
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨S,E,_,_,τ,⟨ha,hi,his,huni,hc,hg⟩,?_⟩
  exact @hasKPEllipticStarValue_of_trace (HeightOneSpectrum.adicAbv K v).Completion _ _ _ _ _ (r+1) n _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (Or.inr rfl) (Nat.succ_pos r) c
    (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    S μ hμ ((εᵥ) v) E _ _ τ ha hi hg u hu hne'

end KPTraceCoverData
end Langlands.KazhdanPatterson
