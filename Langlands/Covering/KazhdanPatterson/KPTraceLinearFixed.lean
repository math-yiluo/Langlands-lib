import Langlands.Covering.KazhdanPatterson.KPTraceWordOperators
import Langlands.Covering.KazhdanPatterson.KPTraceTameFixed
import Langlands.Global.FiniteAdelicGL.PadicComparison

/-! # Ordinary spherical invariance of the tensor operator -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula


variable {K : Type} [Field K] [NumberField K]
  {r : ℕ} {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}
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
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
variable (n : ℕ) [NeZero n]
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "R" => kpTraceLinearAction K r
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
open NumberField IsDedekindDomain
open Langlands.ClassFieldTheory.Global.Artin
open scoped RestrictedProduct
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)

/-- The image consists of vectors fixed by the ordinary spherical subgroups away from `V`. -/
def kpTraceLinearFixed (V : Finset (Global.FinitePlace K)) (T : H →L[ℂ] H) : Prop :=
  ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) r, canonicalL2LocalAction K r v g (T x) = T x

theorem kpTraceLinearCoordinate.integral (v : Global.FinitePlace K) (g : FiniteLocalGL K (r+1) v)
    (hg : g ∈ sphericalSubgroup (padicField v) r) :
    kpTraceLinearCoordinate v g ∈ (I) (.inl v) := by
  rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r] at hg
  have hx := (FiniteAdelicGL.mem_localIntegral K (r+1) v g).mp hg
  have h (x : FiniteCompletion K v) (hx : x ∈ v.adicCompletionIntegers K) :
      (adicComparison v).symm x ∈ O (.inl v) := by
    apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
    apply (adicComparison_mem_integers_iff v _).mp
    rwa [RingEquiv.apply_symm_apply]
  rw [GeneralLinearGroup.mem_integralSubgroup]
  exact ⟨fun i j => h _ (hx.1 i j),fun i j => h _ (hx.2 i j)⟩

private theorem linear_left {f : ∀ w, (L) w → ℂ} (v : Global.FinitePlace K)
    {b : ℂ} (hf : f (.inl v) = b • kpTraceLinearTailUnit (.inl v))
    (g : FiniteLocalGL K (r+1) v) (hg : g ∈ sphericalSubgroup (padicField v) r)
    (x : A) : linearTensor Q f ((e) (kpLinearPlaceMap K r v g) * x) = linearTensor Q f x := by
  obtain ⟨y,rfl⟩ := (Q).surjective x
  rw [← kpTraceLinearCoordinate.single n v,← map_mul,linearTensor_apply,linearTensor_apply]
  apply finprod_congr
  intro w
  rw [RestrictedProduct.mul_apply]
  by_cases hw : w = .inl v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,hf,Pi.smul_apply,Pi.smul_apply]
    simp only [kpTraceLinearTailUnit,Subgroup.mul_mem_cancel_left _ (kpTraceLinearCoordinate.integral v g hg)]
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw,one_mul]

theorem kpTraceLinearOperator.left [MeasurableSpace N] [BorelSpace N]
    {k : N → ℂ} {T : H →L[ℂ] H} (hT : kpTraceLinearOperator k T)
    (y : N) (hk : ∀ g, k (y * g) = k g) (x : H) : R y (T x) = T x := by
  obtain ⟨hδ,_⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  let U : H →ₗᵢ[ℂ] H := ⟨R y,kpTraceLinearAction.norm y⟩
  change U (T x) = T x
  rw [hT.1,← U.integral_comp_comm]
  refine Eq.trans ?_ (integral_mul_left_eq_self (fun g => k g • R g x) y)
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul,hk,map_mul]
  rfl

theorem kpTraceLinearOperator.fixed [MeasurableSpace N] [BorelSpace N]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ)
    (ρ : Measure (Subgroup.center N)) (ψ : Subgroup.center N →* ℂˣ) (a : Subgroup.center N → ℂ)
    {f : ∀ w, (L) w → ℂ} (hf : ∀ v ∉ V, ∃ b : ℂ, f (.inl v) = b • kpTraceLinearTailUnit (.inl v))
    {T : H →L[ℂ] H} (hT : kpTraceLinearOperator (kpTraceSplitCut d α c ρ ψ a (linearTensor Q f)) T) :
    kpTraceLinearFixed V T := by
  intro v hv x g hg
  obtain ⟨b,hb⟩ := hf v hv
  let y := (e) (kpLinearPlaceMap K r v g)
  have h₁ (z : N) : kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α c f (((d) y).2 * z) =
      kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α c f z := by
    unfold kpTraceAdelicLinearTest
    rw [kpTraceNormalizedSplit_translate,show (fun t => linearTensor Q f (y * t)) = linearTensor Q f from
      funext (linear_left n v hb g hg)]
  have h₂ : ∀ z, kpTraceSplitCut d α c ρ ψ a (linearTensor Q f) (((d) y).2 * z) =
      kpTraceSplitCut d α c ρ ψ a (linearTensor Q f) z := by
    intro z
    unfold kpTraceSplitCut kpTraceCutoffAverage
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [Subgroup.subtype_apply]
    rw [← mul_assoc t.val, ← Subgroup.mem_center_iff.mp t.property, mul_assoc ((d) y).2]
    unfold kpTraceAdelicLinearTest at h₁
    rw [h₁]
  have h := hT.left ((d) y).2 h₂ x
  rw [kpTraceLinearAction.split,show (e).symm y = kpLinearPlaceMap K r v g from
    ContinuousMulEquiv.symm_apply_apply _ _] at h
  exact h

end Langlands.KazhdanPatterson
