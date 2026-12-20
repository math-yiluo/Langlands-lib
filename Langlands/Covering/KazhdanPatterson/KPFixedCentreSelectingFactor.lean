import Langlands.Covering.KazhdanPatterson.KPFixedCentreInverseCoefficient
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerSum
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticValue

/-! # Local lifting from a nonzero sector weight -/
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

private theorem equiv_from_surjective {G H V W : Type} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ H V} {ρ : Representation ℂ H W} (e : G →* H) (he : Function.Surjective e)
    (h : Nonempty (Representation.Equiv (π.comp e) (ρ.comp e))) : Nonempty (π.Equiv ρ) := by
  obtain ⟨i⟩ := h
  refine ⟨Representation.Equiv.mk i.toLinearEquiv (fun g => ?_)⟩
  obtain ⟨x,rfl⟩ := he g
  exact i.isIntertwining' x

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

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (R : CuspidalOperatorRealization K r)

/-- The factor in the restricted product coordinates is an inverse coefficient
of a covered target for the specified ordinary component and centre. -/
def IsLiftCoefficient (v : P) (Ω : Z →* ℂˣ) (g : B (.inl v) → ℂ) : Prop :=
  ∃ (U A : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : AddCommGroup A) (_ : Module ℂ A)
    (ρ : Representation ℂ ((W) v) U) (π : Representation ℂ ((G) v) A)
    (S : LocalSplitData (projection ((T) v))),
    C.IsFixedCentreTarget v e R S Ω ρ π ∧
    IsKPInverseCoefficient (ρ.comp (C.traceLocalEquiv v).symm.toMonoidHom) g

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

/-- Selection at one place for any nonzero term of the full sector sum. -/
theorem IsLiftCoefficient.lift (hw : HasKPSectorWeights hδ X t dg F w) (hn : δ ≠ 0)
    (hΩ : Compat χ Ω) (ht : ∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → t.ω y = Ω x)
    (hf : IsKPRestrictedTest (D).liftedLevel (kpTraceCoverRestriction D Ω) F)
    (j : X) (hj : w j ≠ 0) (hd : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val j.val)
    (hz : HasKPCentralAction δ hδ Ω j.val) (v : P)
    (p : Measure (Subgroup.center (B (.inl v)))) [p.IsHaarMeasure]
    {y : B (.inl v) → ℂ} (hy : IsLocallyConstant y) (hk : HasCompactSupport y)
    (he : F (.inl v) = centerAverage p (kpTraceCoverRestriction D Ω (.inl v)) y)
    (hs : C.IsLiftCoefficient e R v Ω (F (.inl v))) :
    IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e δ hδ R j.val := by
  obtain ⟨U,A,_,_,_,_,ρ,π,S,hρ,hs⟩ := hs
  obtain ⟨E,_,_,τ,ha,hi,his,_⟩ := C.exists_fixedCentreComponent v S Ω False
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
  let μ : Measure ((W) v) := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter ((T) v) S (kpFinitePlace_natCast_ne_zero v)) μ
  have : T2Space (B (.inl v)) := d.toHomeomorph.isEmbedding.t2Space
  have : LocallyCompactSpace (B (.inl v)) := d.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology (B (.inl v)) := d.toHomeomorph.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace (B (.inl v)) := d.toHomeomorph.symm.totallyDisconnectedSpace
  let ν := μ.map d.symm
  have : ν.IsHaarMeasure := d.symm.isHaarMeasure_map μ
  have : ν.IsMulRightInvariant := isMulRightInvariant_map d.symm μ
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
  have hτ := isAdmissible_comp_continuousMulEquiv τ d ha
  have hiτ := (isIrreducible_comp_continuousMulEquiv_iff τ d).mpr hi
  have hisτ := his.comp_group d.toMonoidHom ((D).localEmbedding (.inl v)) (fun x =>
    (C.traceLocalEquiv_embedding v (d x)).trans (congrArg ((D).localEmbedding (.inl v))
      (d.symm_apply_apply x)))
  let f : SchwartzBruhat (B (.inl v)) := ⟨y,hy,hk⟩
  have hne := hw.nonzero_of_restricted (Nat.succ_ne_zero r) C.levels C.proj hA hσ hp hf j hj
    (.inl v) ν p hω f hτ hiτ hisτ he
  rw [he] at hs
  have hc : Classification.HasScalarCharacter (τ.comp d.toMonoidHom) (Subgroup.center _).subtype
      (kpTraceCoverRestriction D Ω (.inl v)) := fun z x => hz.scalar_of_isotypic hisτ hiτ z.val
    ((D).localEmbedding_mem_center (.inl v) z.property) x
  have hsel := IsKPInverseCoefficient.equiv_of_trace ν p (f := f) hs
    ((isIrreducible_comp_continuousMulEquiv_iff ρ d).mpr hρ.2.2.1) hiτ hτ hc hne
  obtain ⟨i⟩ := equiv_from_surjective (π := ρ) (ρ := τ) d.toMonoidHom d.surjective hsel
  exact ⟨U,A,_,_,_,_,ρ,π,his.of_equiv i.symm,hρ.1,S,C.isHomeomorph_twisted v S,hρ.2.2⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
