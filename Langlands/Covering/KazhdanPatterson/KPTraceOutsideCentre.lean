import Langlands.Covering.KazhdanPatterson.KPTraceSelectedFamily
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevel

/-! # Unramified central restrictions away from the selected places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => fun w => projection ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open Langlands.ClassFieldTheory.Global.Artin
open Langlands.Automorphic.ContinuousRationalFunctions
open Langlands.Correspondence
section Linear
variable [CompactSpace (AdeleQuotient K)]
  {S : CuspidalOperatorRealization K r} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
  (v : Global.FinitePlace K)
local notation "w" => (Sum.inl v : V)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
private local instance scalarCentralRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance scalarCentralStableAddCommGroup (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralRealizationAddCommGroup {d : ℕ} (S : OperatorRealization K d) :
    AddCommGroup S.Space := Submodule.addCommGroup _

omit [NeZero n] [CompactSpace (AdeleQuotient K)] in
private theorem integral_scalar (a : Fˣ) (ha : scalar a ∈ (I) w) :
    scalar (Units.map (adicComparison v).toMonoidHom a) ∈ FiniteAdelicGL.localIntegral K (r+1) v := by
  let b := Units.map (adicComparison v).toMonoidHom a
  have he : Matrix.GeneralLinearGroup.map (adicComparison v).toRingHom
      (scalar (n := r+1) a) = scalar b := by
    rw [Matrix.GeneralLinearGroup.map_scalar]
    rfl
  rw [← he, FiniteAdelicGL.mem_localIntegral, ← map_inv]
  erw [GeneralLinearGroup.mem_integralSubgroup] at ha
  exact ⟨fun i k => (adicComparison_mem_integers_iff v _).mpr
    ((mem_kpNumberFieldIntegralRings_iff_norm v _).mp (ha.1 i k)),
    fun i k => (adicComparison_mem_integers_iff v _).mpr
    ((mem_kpNumberFieldIntegralRings_iff_norm v _).mp (ha.2 i k))⟩

omit [NeZero n] in
theorem linear_unramified (hχ : S.HasCentralCharacter χ)
    (hs : ∃ f : S.realization.Space, f ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v k f = f)
    (ξ : Subgroup.center ((L) w) →* ℂˣ)
    (hξ : ∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) =
      centralIdeleCharacter K χ (kpPlaceIdeleInclusion w z)) :
    ∀ z : Subgroup.center ((L) w), z.val ∈ (I) w → ξ z = 1 := by
  intro z hz
  obtain ⟨a,rfl⟩ := (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)).surjective z
  erw [hξ, ← finiteIdeleInclusion_of_completion_equiv v (adicComparison v).symm
    (continuous_adicComparison v) (fun x => (adicComparison v).symm_apply_eq.mpr
      (adicComparison_algebraMap v x).symm)]
  obtain ⟨f,hf,hk⟩ := hs
  have he := scalar_finite_centralIdeleCharacter hχ v (Units.map (adicComparison v).toMonoidHom a) f
  rw [hk _ (integral_scalar v a hz)] at he
  exact Units.ext (smul_left_injective ℂ hf (he.symm.trans (one_smul ℂ f).symm))
end Linear

/-- At every outside finite place the adelic central character kills the
central part of the local lifted level. -/
def OutsideCentre (Ω : Z →* ℂˣ) (S₀ : Finset (Global.FinitePlace K)) : Prop :=
  ∀ v ∉ S₀, ∀ z : Subgroup.center (B (.inl v)), z.val ∈ (D).liftedLevel (.inl v) →
    Ω (single (D).coverMap (D).coverMap_mem_center_iff (.inl v) z) = 1

theorem outsideCentre_of_trivialAway (Ω : Z →* ℂˣ) (S₀ : Finset (Global.FinitePlace K))
    {R : Set V} (hR : (D).IsTrivialOnLiftedCentreAway Ω R)
    (hsub : ∀ v, Sum.inl v ∈ R → v ∈ S₀) : C.OutsideCentre Ω S₀ := by
  intro v hv z hz
  apply hR
  rw [RestrictedProductCocycleData.kpTrace_single_val]
  exact (D).localEmbedding_mem_liftedLevelAway (fun h => hv (hsub v h)) hz

theorem exists_outsideCentre (Ω : Z →* ℂˣ) (S₀ : Finset (Global.FinitePlace K)) :
    letI := C.topology
    letI := (D).adelicTopology
    Continuous Ω → ∃ T : Finset (Global.FinitePlace K), S₀ ⊆ T ∧ C.OutsideCentre Ω T := by
  let := C.topology
  let := (D).adelicTopology
  intro hΩ
  obtain ⟨R,hR⟩ := (D).exists_finset_trivialOnLiftedCentre Ω hΩ
  refine ⟨S₀ ∪ R.toLeft,Finset.subset_union_left,C.outsideCentre_of_trivialAway Ω _ hR ?_⟩
  exact fun v hv => Finset.mem_union_right _ (Finset.mem_toLeft.mpr hv)

/-- Any tensor realization with this central character supplies both level
conditions. The two scaled units may be used at every outside finite place. -/
theorem RealizesTensor.tameOutside [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η)
    [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K r} (hχ : S.HasCentralCharacter χ)
    {S₀ : Finset (Global.FinitePlace K)} (hΩ : C.OutsideCentre Ω S₀)
    (hn : ∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (hs : ∀ v ∉ S₀, ∃ f : S.realization.Space, f ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v k f = f)
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hf : ∀ v ∉ S₀, f (.inl v) = (kpTraceUnitScale (m (.inl v)) ((I) (.inl v)) : ℂ) •
      kpTraceLinearTailUnit (.inl v))
    (hu : ∀ v ∉ S₀, u (.inl v) = (kpTraceUnitScale (p (.inl v)) (((I) (.inl v)).comap (P (.inl v))) : ℂ) •
      kpTraceTailUnit D C.ε.val (.inl v)) : C.TameOutside m p ξ η (S₀.disjSum Finset.univ) f u := by
  rintro (v|w) hv
  · have hv' : v ∉ S₀ := fun e => hv (Finset.inl_mem_disjSum.mpr e)
    refine ⟨hn v hv',linear_unramified v hχ (hs v hv') _ (h.2.2.2.1 v),?_,hf v hv',hu v hv'⟩
    intro z hz
    have he := h.2.2.2.2.1 v
    rw [← C.kpTrace_twisted_restriction v Ω] at he
    obtain ⟨y,rfl⟩ := (Subgroup.centerCongr (j v).symm).surjective z
    exact (MonoidHom.ext_iff.mp he y).trans (hΩ v hv' _ hz)
  · exact False.elim (hv (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)))

end KPTraceCoverData
end Langlands.KazhdanPatterson
