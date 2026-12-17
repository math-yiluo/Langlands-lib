import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages
import Langlands.Covering.KazhdanPatterson.KPTraceTensorAssembly

/-! # Matching tensors with a common set of exceptional places -/
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap sectionMap)
open scoped Classical Pointwise RestrictedProduct
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable (matchKind : InfiniteMatchKind)
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom

local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i

open JacquetLanglands BaseChange
local notation "P" => Global.FinitePlace K

/-- The spherical transfer sends the ordinary unit to the covered unit. -/
theorem IsTameUnitPair.finiteMatch (v : P) {f : (L) (.inl v) → ℂ} {u : B (.inl v) → ℂ}
    (h : C.IsTameUnitPair v f u) (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) :
    kpTraceFiniteMatch C v f u := by
  obtain ⟨hv,χ,η,hε,hunr,hp,hf,hu⟩ := h
  obtain ⟨T,hT,_,_,hm⟩ := C.exists_matchingTransfer v hv χ η hε hunr hp ho hr
  exact hm f u (hf.isSphericalHeckeFunction _ χ
    (fun a x => Matrix.GeneralLinearGroup.scalar_commute a x)) (hT.unit hf hu)

variable [∀ w : KTheory.NumberFieldPlace K,
    MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))]
  [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle w).Extension)]
  {m : ∀ w, Measure (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))}
  {p : ∀ w, Measure (Subgroup.center (C.datum.localCocycle w).Extension)}
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
local notation "fc" => kpTensorCentralAverages m ((χ') χ)
local notation "uc" => kpTensorCentralAverages p (kpTraceCoverRestriction D Ω)
local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "u₀" => kpTraceTailUnit D C.ε.val
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

/-- The exceptional set can be chosen before the selected local tests.
Every enlargement works with the same measures and characters. -/
theorem HasRestrictedAverages.eventually_units (h : C.HasRestrictedAverages m p χ Ω)
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (hΩ : Compat χ Ω) :
    ∀ᶠ Y : Finset P in atTop, C.HasOutsideUnits Y ((fc) l₀) ((uc) u₀) := by
  obtain ⟨f,u,ht,he⟩ := C.exists_tame_tensor
  obtain ⟨S,hS⟩ := (h f u ht).outsideUnits C hχ hΩ
  filter_upwards [eventually_ge_atTop S] with Y hY
  intro v
  have hs := hS ⟨v.val,fun hv => v.property (hY hv)⟩
  have hv := hs.choose
  obtain ⟨hf,hu⟩ := he (.inl v.val) hv
  change C.IsTameUnitPair v.val ((fc) f (.inl v.val)) ((uc) u (.inl v.val)) at hs
  unfold kpTensorCentralAverages at hs
  rwa [hf,hu] at hs

/-- The compact factors form a restricted tensor, locally constant at all finite
places. The two central averages match and share a selected elliptic place. -/
def HasMatchingTensor (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    (p : ∀ w : V, Measure (Subgroup.center (B w))) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (Ω : Z →* ℂˣ) (Y : Finset P) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ)
    (kind : InfiniteMatchKind := .pointwise) : Prop :=
  kpTraceTensorFactors D C.ε.val f u ∧
    (∀ v : P, IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v))) ∧
    C.HasOutsideUnits Y (kpTensorCentralAverages m ((χ') χ) f)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) ∧
    C.HasEllipticMatchingFactors Y (kpTensorCentralAverages m ((χ') χ) f)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) kind

/-- Assemble the tensor from the local hypotheses at the selected places
and at infinity, with ordinary and genuine unit functions elsewhere. -/
theorem HasOutsideUnits.matchingTensorOfKind {Y : Finset P}
    (h : C.HasOutsideUnits Y ((fc) l₀) ((uc) u₀))
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hinf : ∀ v : NumberField.InfinitePlace K, C.LocalTest (.inr v) (f (.inr v)) (u (.inr v)))
    (hm : C.MatchesAtInfinity matchKind ((fc) f) ((uc) u))
    (hs : ∀ v ∈ Y, C.LocalTest (.inl v) (f (.inl v)) (u (.inl v)) ∧
      IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v)) ∧
      IsKPPowerMatch (kpFinitePlace_natCast_ne_zero (n := n) v)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c ((fc) f (.inl v))
        ((uc) u (.inl v) ∘ C.traceLocalEquiv v))
    (he : ∃ v ∈ Y, IsEllipticSupported ((fc) f (.inl v)) ∧
      ∀ y, (uc) u (.inl v) y ≠ 0 → IsRegularElliptic y.right)
    (ht : ∀ v ∉ Y, f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v)) :
    C.HasMatchingTensor m p χ Ω Y f u matchKind := by
  have hout : C.HasOutsideUnits Y ((fc) f) ((uc) u) := by
    intro v
    unfold kpTensorCentralAverages
    rw [(ht _ v.property).1,(ht _ v.property).2]
    exact h v
  refine ⟨C.tensorFactors_of_tail f u ?_ ?_,?_,hout,⟨⟨fun v hv => (hs v hv).2.2.2,?_⟩,hm⟩,he⟩
  · rintro (v|v)
    · by_cases hv : v ∈ Y
      · exact (hs v hv).1
      rw [(ht v hv).1,(ht v hv).2]
      simpa only [one_smul] using C.localTest_smul (.inl v) (h ⟨v,hv⟩).choose 1 1
    exact hinf v
  · have hfin : (Sum.inl '' (Y : Set P) ∪ Set.range Sum.inr : Set V).Finite :=
      (Y.finite_toSet.image _).union (Set.finite_range _)
    filter_upwards [hfin.compl_mem_cofinite] with w hw
    cases w with
    | inr v => exact (hw (Or.inr ⟨v,rfl⟩)).elim
    | inl v => exact ht v (fun hv => hw (Or.inl ⟨v,hv,rfl⟩))
  · intro v
    by_cases hv : v ∈ Y
    · exact ⟨(hs v hv).2.1,(hs v hv).2.2.1⟩
    rw [(ht v hv).1,(ht v hv).2]
    exact ⟨(kpTraceLinearTailUnit_test v).1,(C.tameUnit_test v (h ⟨v,hv⟩).choose).1⟩
  · intro v hv
    exact IsTameUnitPair.finiteMatch C v (hout ⟨v,hv⟩) ho hr

end KPTraceCoverData

namespace KPTraceCoverData
/-- Specialization to pointwise matching at infinity. -/
theorem HasOutsideUnits.matchingTensor :
    type_of% (@HasOutsideUnits.matchingTensorOfKind .pointwise) :=
  @HasOutsideUnits.matchingTensorOfKind .pointwise
end KPTraceCoverData
end Langlands.KazhdanPatterson
