import Langlands.Covering.KazhdanPatterson.KPLeviScalarBlocks
import Langlands.Covering.KazhdanPatterson.KPLeviSummandParameter

/-! # Spherical scalars on the twisted local determinant-power subgroup -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open GeneralLinear Langlands.Analysis Langlands.UnitaryOccurrence Filter
open Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {M E : Type} [Group M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Transport the scalar test on a subgroup, with level given by intersection. -/
theorem HasScalarFixedPairs.restrict_equiv {G H : Type} [Group G] [Group H]
    (π : G →* (E →L[ℂ] E)) (ρ : H →* (E →L[ℂ] E)) (e : G ≃* H)
    (A L : Subgroup G) (B K : Subgroup H) (ha : ∀ x, e x ∈ B ↔ x ∈ A)
    (hl : ∀ x, e x ∈ K ↔ x ∈ L) (he : ∀ x, π x = ρ (e x))
    (h : HasScalarFixedPairs (ρ.comp B.subtype) (K.comap B.subtype)) :
    HasScalarFixedPairs (π.comp A.subtype) (L.comap A.subtype) := by
  refine h.pullback (fun z => ⟨e z.val,(ha _).mpr z.property⟩) (fun z => he z.val) ?_
  intro v hv
  refine mem_fixedSpace.mpr fun z hz => ?_
  obtain ⟨x,hx⟩ := e.surjective z.val
  have xa := (ha x).mp (hx.symm ▸ z.property : e x ∈ B)
  have xl := (hl x).mp (hx.symm ▸ (show z.val ∈ K from hz) : e x ∈ K)
  change ρ z.val v = v
  rw [← hx, ← he]
  exact mem_fixedSpace.mp hv ⟨x,xa⟩ xl

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "b" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "N" => (determinantPowerSubgroup n (r+1) Fv).comap (projection σ)
local notation "J" => C.datum.localEmbedding b

theorem traceLocalEquiv_right (x : (σ).Extension) :
    (C.traceLocalEquiv v x).right = x.right := by
  have h := C.twistedEmbedding_right_self v x
  rw [twistedEmbedding, C.traceLocalEquiv_embedding v, C.datum.localEmbedding_right,
    RestrictedProduct.mulSingle_eq_same] at h
  exact h

private theorem mem_power (y : (C.datum.localCocycle b).Extension) :
    y ∈ C.localFinitePower b ↔ y.right ∈ determinantPowerSubgroup n (r+1) Fv := Iff.rfl

theorem traceLocalEquiv_power (x : (σ).Extension) :
    C.traceLocalEquiv v x ∈ C.localFinitePower b ↔ x ∈ N := by
  refine (C.mem_power v _).trans ?_
  exact Iff.of_eq (congrArg (fun g => g ∈ determinantPowerSubgroup n (r+1) Fv)
    (C.traceLocalEquiv_right v x))

/-- In twisted coordinates test the determinant-power subgroup against the
intersection of the normalized split level with this subgroup. -/
def HasScalarTwistedPower (π : C.datum.cocycle.Extension →* (E →L[ℂ] E))
    (hv : b ∈ kpNumberFieldTamePlaces (K := K) n) : Prop :=
  HasScalarFixedPairs (π.comp ((C.twistedEmbedding v).comp (N).subtype))
    ((C.tameSplit v hv).lift.range.comap (N).subtype)

variable [CompleteSpace E] [Nontrivial E] {ρ : Representation ℂ M E} {j : C.datum.cocycle.Extension →* M}
  (hn : ∀ m x, ‖ρ m x‖ = ‖x‖) (hi : IsIrreducibleAction ρ)
  (hj : C.IsGenuineFactor ρ j) (hr : n.Coprime (r+1))

include hi hj hr in
/-- At almost every finite place a genuine factor has scalar fixed pairs
on the twisted determinant-power group. -/
theorem eventually_scalarTwistedPower :
    ∀ᶠ w : Global.FinitePlace K in cofinite, ∀ hw : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n,
      C.HasScalarTwistedPower w ((boundedAction ρ hn).comp j) hw := by
  let := C.topology
  have hco : Tendsto (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  filter_upwards [hco.eventually C.levels,C.eventually_factor_fixed hn hj] with w ho hf hw
  have h := (C.factor_place_bounds hn hi hj hr w).2 ⟨hw,ho⟩ hf
  exact HasScalarFixedPairs.restrict_equiv (((boundedAction ρ hn).comp j).comp (C.twistedEmbedding w))
    _ (C.traceLocalEquiv w) _ _ _ _ (C.traceLocalEquiv_power w) (C.traceLocalEquiv_level w hw)
    (fun x => congrArg ((boundedAction ρ hn).comp j) (C.traceLocalEquiv_embedding w x)) h.fixedPairs

end KPTraceCoverData
end Langlands.KazhdanPatterson
