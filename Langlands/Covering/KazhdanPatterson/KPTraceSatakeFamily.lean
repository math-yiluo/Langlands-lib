import Langlands.Covering.KazhdanPatterson.KPTraceSpectralReduction
import Langlands.Covering.KazhdanPatterson.KPLinearTraceWeight
import Langlands.Covering.KazhdanPatterson.KPIsobaricBlockProduct
import Langlands.Covering.KazhdanPatterson.KPLinearFixedSupport
import Langlands.Covering.KazhdanPatterson.KPSphericalWordTests

/-! # Outside Satake characters of the simple trace comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {V : Finset (FinitePlace K)}

/-- The linear indices are cuspidal classes, with the full outside level imposed. -/
abbrev kpTraceLinearIndex (r : ℕ) (V : Finset (FinitePlace K)) :=
  {A : PositiveRankCuspidalClass K // KPLinearSupport r V A}

local notation "I" => kpTraceLinearIndex r V
local notation "W" => {v // v ∉ V}
set_option quotPrecheck false
local notation "L" => fun i : I => kpLinearParameters r V i.val

/-- The class selected by the outside fixed vectors in the comparison. -/
def kpTraceLinearIndex.of_fixed (S : CuspidalOperatorRealization K r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (h : ∀ v ∉ V, ∃ φ : S.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) v,
        S.realization.localRepresentation v k φ = φ) : I := by
  refine ⟨PositiveRankCuspidalClass.ofFixedRank S.isoClass, kpLinearSupport_of_fixed hS ?_⟩
  intro v hv
  obtain ⟨φ, hn, hf⟩ := h v hv
  exact (Submodule.ne_bot_iff _).mpr ⟨φ, fun k => hf k.val k.property, hn⟩

/-- Strong multiplicity one on the level-restricted spectrum. -/
theorem kpTraceLinearIndex.injective : Function.Injective (L) := by
  intro i j h
  have he := i.property.isobaric.unique j.property.isobaric (Filter.Eventually.of_forall
    fun v hv _ => congrArg Eigenvalues.eulerPolynomial (congrFun h ⟨v, hv⟩))
  exact Subtype.ext (Multiset.singleton_inj.mp he)

variable {J : Type} (u : J → {v // v ∉ V} → Eigenvalues (r + 1))

/-- Evaluate outside spherical tests on both parameter families. -/
def kpTraceSatakeFamily (k : I ⊕ J) (w : W) : SphericalHeckeAlgebra (padicField w.val) r →ₐ[ℂ] ℂ :=
  kpSatakeEvaluation (padicField w.val) (Sum.elim (L) u k w)

local notation "χ" => kpTraceSatakeFamily u

theorem kpTraceSatakeFamily.eq_iff (k k' : I ⊕ J) :
    (∀ w, χ k w = χ k' w) ↔ Sum.elim (L) u k = Sum.elim (L) u k' := by
  constructor
  · intro h
    funext w
    apply eq_of_standardHeckeScalar_eq (padicField w.val)
    intro j
    rw [← kpSatakeEvaluation_spec (padicField w.val) _ j,
      ← kpSatakeEvaluation_spec (padicField w.val) _ j]
    exact DFunLike.congr_fun (h w) _
  · intro h w
    unfold kpTraceSatakeFamily
    rw [h]

theorem kpTraceSatakeFamily.unique (i₀ i : I) (h : ∀ w, χ (.inl i) w = χ (.inl i₀) w) : i = i₀ :=
  kpTraceLinearIndex.injective ((kpTraceSatakeFamily.eq_iff u _ _).mp h)

theorem kpTraceSatakeFamily.fiber_iff (i₀ : I) (j : J) :
    (∀ w, χ (.inr j) w = χ (.inl i₀) w) ↔ u j = (L) i₀ :=
  kpTraceSatakeFamily.eq_iff u _ _

private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

variable (hu : ∀ j (w : {v // v ∉ V}), KPUnitarySatakeParameter (padicField w.val) (u j w))
include hu in
theorem kpTraceSatakeFamily.bound_star (k : I ⊕ J) (w : W)
    (x : SphericalHeckeAlgebra (padicField w.val) r) :
    ‖χ k w x‖ ≤ (∫ g, ‖x g‖ ∂sphericalHaar (padicField w.val) r) ∧
      χ k w (star x) = starRingEnd ℂ (χ k w x) := by
  have h : KPUnitarySatakeParameter (padicField w.val) (Sum.elim (L) u k w) := by
    cases k with
    | inl i => exact i.property.unitary w
    | inr j => exact hu j w
  exact h.bound_star (kpSatakeEvaluation_spec _ _) x

include hu in
theorem kpTraceSatakeFamily.momentFamily (i₀ : I) {B : ℂ} (hB : B ≠ 0)
    (m : kpTraceFiber (χ) i₀ → ℕ) {P : Type} [Fintype P]
    {Test : P → Type} {supported : ∀ v, Test v → Prop} {a : ∀ v, Test v → ℂ}
    {b : kpTraceFiber (χ) i₀ → ∀ v, Test v → ℂ}
    (hm : ∀ d : ∀ v, Test v, (∀ v, supported v (d v)) →
      kpTraceHeckeLimit (χ) i₀ (∏ v, a v (d v)) (fun j => (m j : ℂ) * (B * ∏ v, b j v (d v)))) :
    kpTraceMomentFamily (χ) i₀ B m supported a b := by
  refine ⟨hB, ?_, ?_, kpTraceSatakeFamily.unique u i₀, hm⟩
  · exact fun w x => ⟨_, fun k => (kpTraceSatakeFamily.bound_star u hu k w x).1⟩
  · exact fun w x => ⟨star x, fun k => (kpTraceSatakeFamily.bound_star u hu k w x).2⟩

section LinearTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The linear Hecke moments are sums over the level-restricted index set, with
no contribution from the extension of the trace weights to other classes. -/
theorem kpTraceSatakeFamily.linear_hasSum
    (B : Lp ℂ 2 (canonicalMeasure K GLG) →L[ℂ] Lp ℂ 2 (canonicalMeasure K GLG))
    (d : KPLinearIndex K r → ℝ) (t : ℝ)
    (hfix : ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) r,
      canonicalL2LocalAction K r v g (B x) = B x)
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL))
    (R : Finset W) (f : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r) :
    HasSum (fun i : I => kpLinearTraceWeight B d t i.val * ∏ w ∈ R, χ (.inl i) w (f w))
      (∑' A, kpLinearTraceWeight B d t A * ∏ w ∈ R,
        kpSatakeEvaluation (padicField w.val) (kpLinearParameters r V A w) (f w)) := by
  have hz (A : PositiveRankCuspidalClass K) (h : A ∉ Set.range (Subtype.val : I → _)) :
      kpLinearTraceWeight B d t A = 0 := by
    by_contra hn
    exact h ⟨⟨A, kpLinearTraceWeight_support B d t hfix A hn⟩, rfl⟩
  have hs := (kpLinearTraceWeight_summable_spherical B d t hfix hB R f).hasSum
  let c := fun A => kpLinearTraceWeight B d t A * ∏ w ∈ R,
    kpSatakeEvaluation (padicField w.val) (kpLinearParameters r V A w) (f w)
  have hz' : ∀ A ∉ Set.range (Subtype.val : I → _), c A = 0 := by
    intro A h
    unfold c
    rw [hz A h, zero_mul]
  exact (Subtype.val_injective.hasSum_iff hz').mpr hs

end LinearTrace
end Langlands.KazhdanPatterson
