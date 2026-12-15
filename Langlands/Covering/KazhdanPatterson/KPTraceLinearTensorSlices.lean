import Langlands.Covering.KazhdanPatterson.KPTraceLinearCut
import Langlands.BaseChange.CuspFormRingEquiv

/-! # Cuspidal slices of linear restricted tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped NNReal Classical
open Filter BaseChange kpTraceCentreCoordinates
open scoped RestrictedProduct
open private split_one from Langlands.Covering.KazhdanPatterson.KPTraceTensorInsertion

section
variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

/-- The local supercusp condition with the Borel measurable structure. -/
def kpTraceLinearSupercusp (f : GeneralLinear m F → ℂ) : Prop :=
  letI : MeasurableSpace (GeneralLinear m F) := borel _
  IsGLSupercuspForm f

theorem kpTraceLinearSupercusp.vanishing {f : GeneralLinear m F → ℂ}
    (hs : kpTraceLinearSupercusp f) (hc : Continuous f) (hk : HasCompactSupport f) :
    HasVanishingConstantTerms f := by
  let : MeasurableSpace (GeneralLinear m F) := borel _
  let : BorelSpace (GeneralLinear m F) := ⟨rfl⟩
  intro B hB μ hμ
  refine ⟨fun x y => ?_, hs B hB μ hμ⟩
  let T := (Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)
  have he := T.isClosedEmbedding.comp (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal
  exact (hc.comp he.continuous).integrable_of_hasCompactSupport (hk.comp_isClosedEmbedding he)
end

section
variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {J : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  (q : (Πʳ i, [G i, J i]) ≃ₜ* H) {u : ∀ w, G w → ℂ}

theorem kpTrace_linearTensor_slice (hu : ∀ᶠ w in cofinite, ∀ k ∈ J w, u w k = 1)
    (i : ι) (x y : H) : ∃ a b : G i, ∃ c : ℂ, ∀ g : G i,
    linearTensor q u (x * q (RestrictedProduct.mulSingle J i g) * y) = c * u i (a * g * b) := by
  obtain ⟨x,rfl⟩ := q.surjective x
  obtain ⟨y,rfl⟩ := q.surjective y
  refine ⟨x i, y i, ∏ᶠ w ∈ Set.univ \ {i}, u w ((x * y) w), fun g => ?_⟩
  let t := RestrictedProduct.mulSingle J i g
  have hfin : Function.HasFiniteMulSupport fun w => u w ((x * t * y) w) := by
    apply eventually_cofinite.mp
    filter_upwards [hu,(x * t * y).eventually] with w hw hz
    exact hw _ hz
  rw [← map_mul, ← map_mul, linearTensor_apply, split_one i _ hfin, mul_comm]
  congr 1
  · apply finprod_mem_congr rfl
    intro w hw
    simp only [t, RestrictedProduct.mul_apply,RestrictedProduct.mulSingle_eq_of_ne _ _
      (show w ≠ i from hw.2),mul_one]
  · simp only [t, RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_same]
end

open scoped _root_.CategoryTheory.MonObj
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "e" => adelicHomeomorph K (r+1)
variable (n : ℕ) [NeZero n] (v : Global.FinitePlace K)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

theorem kpTraceLinearSupercusp.slices {u : ∀ w, (L) w → ℂ}
    (hu : ∀ᶠ w in cofinite, ∀ k ∈ (J) w, u w k = 1)
    (hs : kpTraceLinearSupercusp (F := (HeightOneSpectrum.adicAbv K v).Completion) (u (.inl v)))
    (hc : Continuous (u (.inl v))) (hk : HasCompactSupport (u (.inl v))) :
    kpTraceLinearSlices v (linearTensor Q u ∘ (e)) := by
  intro x y
  obtain ⟨a,b,c,h⟩ := kpTrace_linearTensor_slice Q hu (.inl v) ((e) x) ((e) y)
  have hv := (((kpTraceLinearSupercusp.vanishing (F := (HeightOneSpectrum.adicAbv K v).Completion) hs hc hk).comp_mul_right b).comp_mul_left a).const_mul c
  have ht := hasVanishingConstantTerms_comp_ringEquiv (adicComparison v).symm
    (continuous_adicComparison_symm v) (continuous_adicComparison v) hv
  change HasVanishingConstantTerms (fun g => linearTensor Q u ((e) (x * kpLinearPlaceMap K r v g * y)))
  have he (g : GeneralLinear (r+1) (FiniteCompletion K v)) :
      linearTensor Q u ((e) (x * kpLinearPlaceMap K r v g * y)) =
        c * u (.inl v) (a * kpTraceLinearCoordinate v g * b) := by
    rw [map_mul, map_mul, ← kpTraceLinearCoordinate.single n v]
    exact h (kpTraceLinearCoordinate v g)
  simp_rw [he]
  exact ht

end Langlands.KazhdanPatterson
