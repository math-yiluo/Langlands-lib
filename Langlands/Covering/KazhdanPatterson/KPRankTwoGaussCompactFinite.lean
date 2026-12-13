import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussTorusSum
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Compact finiteness of rank-two Gauss sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex)
open KTheory Filter Langlands.Archimedean Langlands.Global
open RestrictedProductCocycleData
open Langlands.Covering.GenuineAutomorphic Langlands.Covering.CentralCover
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical NumberField _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

private theorem finite_left_sum {E : Type*} [Group E] {ι : Type*} (a : ι → E)
    (H : Subgroup E) (f : E → ℂ) (hs : ∀ g, Summable fun i => f (a i * g))
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : H =>
      fun g => f (g * k.val)))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : H =>
      fun g => ∑' i, f (a i * (g * k.val)))) := by
  let W := Submodule.span ℂ (Set.range fun k : H => fun g => f (g * k.val))
  have hs' (φ : W) (g : E) : Summable fun i => φ.val (a i * g) := by
    obtain ⟨φ, hφ⟩ := φ
    change Summable fun i => φ (a i * g)
    induction hφ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      simpa only [mul_assoc] using hs (g * k.val)
    | zero => exact summable_zero
    | add _ _ _ _ h h' => exact h.add h'
    | smul c _ _ h => exact h.mul_left c
  let L : W →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun φ g => ∑' i, φ.val (a i * g)
      map_add' := fun φ ψ => funext fun g => (hs' φ g).tsum_add (hs' ψ g)
      map_smul' := fun c φ => funext fun g => tsum_mul_left }
  let : FiniteDimensional ℂ W := hf
  apply Submodule.finiteDimensional_of_le (S₂ := L.range) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨_, Submodule.subset_span ⟨k, rfl⟩⟩, ?_⟩
  funext g
  exact tsum_congr fun i => congrArg f (mul_assoc (a i) g k.val)

private theorem finite_product_span {X : Type*} {ι : Type*} [Fintype ι]
    (W : ι → Submodule ℂ (X → ℂ)) (h : ∀ i, FiniteDimensional ℂ (W i)) (b : X → ℂ) :
    ∃ U : Submodule ℂ (X → ℂ), FiniteDimensional ℂ U ∧
      ∀ (c : ℂ) (φ : ι → X → ℂ), (∀ i, φ i ∈ W i) →
        (fun x => c * b x * ∏ i, φ i x) ∈ U := by
  suffices ∀ s : Finset ι, ∃ U : Submodule ℂ (X → ℂ), U.FG ∧
      ∀ (c : ℂ) (φ : ι → X → ℂ), (∀ i, φ i ∈ W i) →
        (fun x => c * b x * ∏ i ∈ s, φ i x) ∈ U by
    obtain ⟨U, hU, hmem⟩ := this .univ
    exact ⟨U, Module.Finite.iff_fg.mpr hU, hmem⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Submodule.span ℂ {b}, Submodule.fg_span_singleton _, fun c φ _ => ?_⟩
    simp only [Finset.prod_empty, mul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton b))
  | @insert i s hi ih =>
    obtain ⟨U, hU, hmem⟩ := ih
    refine ⟨U * W i, hU.mul (Module.Finite.iff_fg.mp (h i)), fun c φ hφ => ?_⟩
    simp only [Finset.prod_insert hi, ← mul_assoc]
    convert Submodule.mul_mem_mul (hmem c φ hφ) (hφ i) using 1
    funext x
    simp only [Pi.mul_apply]
    ring

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "Pr" => kpNumberFieldAdelicProjection D
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "J[" p "]" => C.gaussComplexCoverEquiv (IsTotallyComplex.isComplex p)

variable [IsTotallyComplex K] {ε : rootsOfUnity n K →* ℂˣ}

/-- The infinite factors arise from unitary-finite functions in split complex coordinates. -/
def HasCompactFiniteComplexFactors (ε : rootsOfUnity n K →* ℂˣ)
    (F : ∀ v : V, E[v] → ℂ) : Prop :=
  ∀ p : NumberField.InfinitePlace K, ∃ f : G → ℂ,
    F (.inr p) = C.gaussComplexTestVector ε p f ∧
    f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ G) (unitaryCompact ℂ 2)

private theorem complex_projection_unitary (ζ : (D).RestrictedLocalCovers)
    (hζ' : (D).coverMap ζ ∈ infiniteCompactPreimage Pr) (p : NumberField.InfinitePlace K) :
    (J[p] (ζ (.inr p))).2 ∈ unitaryCompact ℂ 2 := by
  obtain ⟨x, hx, he⟩ := hζ'
  have hr : projection ((D).localCocycle (.inr p)) (ζ (.inr p)) =
      Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval p) x := by
    rw [← kpAdelicGLEval_ofInfinite_inr, show AdelicGL.ofInfinite K 2 x = _ from he,
      kpAdelicGLEval_projection_coverMap]
    rfl
  change kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
    (projection _ (ζ (.inr p))) ∈ unitaryCompact ℂ 2
  rw [hr]
  exact ((mem_standardInfiniteCompact_iff K 2 x).mp hx).2 ⟨p, IsTotallyComplex.isComplex p⟩

local notation "P" => NumberField.InfinitePlace K
local notation "A" => C.datum.cocycle.Extension
local notation "R" => C.datum.RestrictedLocalCovers

omit [IsTotallyComplex K] in
private theorem finprod_split_arch (w : V → ℂ) (hw : Function.HasFiniteMulSupport w)
    (a : P → ℂ) :
    (∏ᶠ v, w v * Sum.elim (fun _ => 1) a v) = (∏ᶠ v, w v) * ∏ p, a p := by
  let u : V → ℂ := Sum.elim (fun _ => 1) a
  have hu : Function.HasFiniteMulSupport u := by
    refine Set.Finite.subset (Set.finite_range (Sum.inr : P → V)) ?_
    rintro (v | p) hv
    · exact (hv rfl).elim
    · exact ⟨p, rfl⟩
  rw [finprod_mul_distrib hw hu, finprod_eq_prod_of_mulSupport_subset u
    (s := Finset.univ.map Function.Embedding.inr), Finset.prod_map]
  · rfl
  · rintro (v | p) hv
    · exact (hv rfl).elim
    · simp

set_option maxHeartbeats 800000 in
private theorem compact_tensor_formula {F : ∀ v : V, E[v] → ℂ}
    (hF : (D).IsGenuineLocalFactors ε F) (f : P → G → ℂ)
    (hf : ∀ p : P, F (.inr p) = C.gaussComplexTestVector ε p (f p)) :
    ∃ b : A → ℂ, ∀ k : infiniteCompactPreimage Pr, ∃ (c : ℂ) (y : P → unitaryCompact ℂ 2),
      ∀ g : A, (D).restrictedTensor F (g * k.val) = c * b g *
        ∏ p : P, f p ((J[p] (((D).coverMap_surjective g).choose (.inr p))).2 * (y p).val) := by
  let B (ξ : R) : V → ℂ := Sum.elim (fun v => F (.inl v) (ξ (.inl v)))
    (fun p => (ε (J[p] (ξ (.inr p))).1 : ℂ))
  have hinl : ∀ᶠ v : V in cofinite, ∃ v', v = .inl v' := by
    filter_upwards [(Set.finite_range (Sum.inr : P → V)).compl_mem_cofinite] with v hv
    rcases v with v | p
    · exact ⟨v, rfl⟩
    · exact (hv ⟨p, rfl⟩).elim
  refine ⟨fun g => ∏ᶠ v, B ((D).coverMap_surjective g).choose v, ?_⟩
  rintro ⟨k, hk⟩
  obtain ⟨ζ, rfl⟩ := (D).coverMap_surjective k
  let w : V → ℂ := Sum.elim (fun v => (ε (ζ (.inl v)).left : ℂ))
    (fun p => (ε (J[p] (ζ (.inr p))).1 : ℂ))
  have hw : Function.HasFiniteMulSupport w := by
    apply eventually_cofinite.mp
    filter_upwards [hinl, ζ.eventually] with v hv h
    obtain ⟨v, rfl⟩ := hv
    change (ε (ζ (.inl v)).left : ℂ) = 1
    rw [(((D).mem_liftedLevel_iff _ _).mp h).1, map_one, Units.val_one]
  let y (p : P) : unitaryCompact ℂ 2 := ⟨_, C.complex_projection_unitary ζ hk p⟩
  refine ⟨∏ᶠ v, w v, y, fun g => ?_⟩
  let ξ := ((D).coverMap_surjective g).choose
  have hξ : (D).coverMap ξ = g := ((D).coverMap_surjective g).choose_spec
  have hb : Function.HasFiniteMulSupport (B ξ) := by
    apply eventually_cofinite.mp
    filter_upwards [hinl, hF.eventually_eq_one, ξ.eventually] with v hv h h'
    obtain ⟨v, rfl⟩ := hv
    exact h _ h'
  let a (p : P) := f p ((J[p] (ξ (.inr p))).2 * (y p).val)
  change (D).restrictedTensor F (g * (D).coverMap ζ) =
    (∏ᶠ v, w v) * (∏ᶠ v, B ξ v) * ∏ p, a p
  rw [← finprod_mul_distrib hw hb, ← finprod_split_arch (fun v => w v * B ξ v) (hw.mul hb) a,
    ← hξ, ← map_mul, hF.restrictedTensor_coverMap]
  apply finprod_congr
  rintro (v | p)
  · obtain ⟨x, _, he⟩ := hk
    have hr : (ζ (.inl v)).right = 1 := by
      rw [← kpAdelicGLEval_projection_coverMap D ζ (.inl v),
        ← show AdelicGL.ofInfinite K 2 x = _ from he, kpAdelicGLEval_ofInfinite_inl]
    have heq : ζ (.inl v) = inl ((D).localCocycle (.inl v)) (ζ (.inl v)).left :=
      NormalizedTwoCocycle.Extension.ext rfl hr
    rw [RestrictedProduct.mul_apply, heq, Subgroup.mem_center_iff.mp
      (((D).localCocycle (.inl v)).inl_mem_center _) _, hF.genuine]
    exact (mul_one (w (.inl v) * B ξ (.inl v))).symm
  · change F (.inr p) (ξ (.inr p) * ζ (.inr p)) =
      (ε (J[p] (ζ (.inr p))).1 : ℂ) * (ε (J[p] (ξ (.inr p))).1 : ℂ) * a p
    simp only [hf p, gaussComplexTestVector, kpRankTwoGaussComplexCoverSection,
      map_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, a, y]
    rw [mul_comm (ε (J[p] (ξ (.inr p))).1 : ℂ)]

set_option maxHeartbeats 600000 in
/-- The compact orbit of the restricted tensor lies in a fixed multiple of the product of
pulled-back local orbit spaces. -/
theorem isInfiniteCompactFinite_gaussTensor {F : ∀ v : V, E[v] → ℂ}
    (hF : (D).IsGenuineLocalFactors ε F) (hinf : C.HasCompactFiniteComplexFactors ε F) :
    IsInfiniteCompactFinite Pr ((D).restrictedTensor F) := by
  choose f hf hfin using hinf
  obtain ⟨b, hb⟩ := C.compact_tensor_formula hF f hf
  let W (p : P) := Submodule.span ℂ (Set.range fun y : unitaryCompact ℂ 2 =>
    fun g : G => f p (g * y.val))
  let L (p : P) : (G → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun φ g => φ (J[p] (((D).coverMap_surjective g).choose (.inr p))).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hW (p : P) : FiniteDimensional ℂ ((W p).map (L p)) := by
    let : FiniteDimensional ℂ (W p) := hfin p
    infer_instance
  obtain ⟨U, hU, hmem⟩ := finite_product_span _ hW b
  apply Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  obtain ⟨c, y, he⟩ := hb k
  change (fun g : A => (D).restrictedTensor F (g * k.val)) ∈ U
  rw [funext he]
  exact hmem c (fun p => L p (fun g => f p (g * (y p).val)))
    (fun p => ⟨_, Submodule.subset_span ⟨y p, rfl⟩, rfl⟩)

local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "HB" => C.gaussAdelicTorus_le_borel (S := S)
local notation "Q" => (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 C.rationalLift

set_option maxHeartbeats 600000 in
/-- Compact finiteness passes through the rational torus sum of the Whittaker tensor. -/
theorem isInfiniteSubgroupFinite_gaussWhittakerTorusSum {ωStar : H →* ℂˣ}
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F)
    (hinf : C.HasCompactFiniteComplexFactors ε F)
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (haway : ∀ v : FinitePlace K, v ∉ S → F (.inl v) = C.gaussTameTestVector HB ωStar v) :
    IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K 2)
      (C.gaussWhittakerTorusSum F) := by
  rw [kpArchimedeanCompact, isInfiniteSubgroupFinite_generalLinear_iff,
    generalLinearMatrixProjection_kpCoverProjection]
  let a (q : Q) := C.rationalLift (diagonalMatrixUnits K (Quotient.out q))
  refine finite_left_sum a (infiniteCompactPreimage Pr) ((D).restrictedTensor F) ?_
    (C.isInfiniteCompactFinite_gaussTensor hF hinf)
  let _ := C.localTopology
  let _ := (D).adelicTopology
  intro g
  obtain ⟨s, hs, h⟩ := C.gaussWhittakerTorusSum_locallyFinite hF htame haway g
  apply summable_of_hasFiniteSupport
  apply hs.subset
  intro q hq
  have hmem := h.self_of_nhds (Quotient.out q) hq
  rwa [show (QuotientGroup.mk (Quotient.out q) : Q) = q from Quotient.out_eq q] at hmem

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
