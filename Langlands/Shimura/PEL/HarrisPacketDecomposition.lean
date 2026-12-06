import Langlands.Shimura.PEL.HarrisPacketCohomologyReduction
import Langlands.Shimura.PEL.HarrisGKSubmoduleProof
import Langlands.Shimura.PEL.HarrisGKDeterminationCompact
import Langlands.Shimura.PEL.HarrisIrreducibleCoefficientFinite
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientCentre
import Langlands.Shimura.PEL.HarrisKottwitzComponentCount
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisPacketRankTwoChart
import Langlands.Shimura.PEL.HarrisPacketRankTwoWeights
import Langlands.Shimura.PEL.HarrisPacketSummandRealization
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # Decomposition of the finite vectors of a Harris packet member -/

noncomputable section

open Algebra NumberField MeasureTheory Set Filter
open Langlands.Archimedean Langlands.FiniteVectors Langlands.Automorphic
open Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct InnerProductSpace DirectSum Topology ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₀" => harrisCompactFactor D C
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔤₀" => D.realLieAlgebra
local notation "ν'" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real

private local instance : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _

variable {D C} (P : RealRepresentation.{u,v,w,h} D C)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (hU : P.IsUnitaryOnNormOne)

local notation "V" => P.finitePart.toSubmodule

private def carrier (S : Submodule ℂ V) : Submodule ℂ P.Space := S.map (V).subtype

private theorem mem_carrier (S : Submodule ℂ V) (x : V) : (x : P.Space) ∈ carrier P S ↔ x ∈ S := by
  rw [carrier, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (Subtype.ext he : y = x) ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

include hχ in
private theorem finite_mem_of_mem_closure (S : Submodule ℂ V)
    (hS : PlaceComponent.IsStable P.compactAction P.lie S) (x : V)
    (hx : (x : P.Space) ∈ (carrier P S).topologicalClosure) : x ∈ S := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := (σ).points_t2Space ℝ
  let : CompactSpace K₀ := compactSpace_harrisCompactFactor D C
  let : MeasurableSpace K₀ := borel K₀
  let : BorelSpace K₀ := ⟨rfl⟩
  let μ : Measure K₀ := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let S₀ : Subrepresentation (normCompactRepresentation K₀ P.action) :=
    ⟨carrier P S, fun k _ hy => by
      rw [carrier, Submodule.mem_map] at hy ⊢
      obtain ⟨y, hy, rfl⟩ := hy
      let k' : K∞ := ⟨k.val, k.prop.1⟩
      exact ⟨P.compactAction k' y, hS.1 k' y hy, rfl⟩⟩
  have hfin : ∀ y ∈ S₀.toSubmodule, IsFiniteVector (normCompactRepresentation K₀ P.action) y := by
    intro z hz
    change z ∈ carrier P S at hz
    rw [carrier, Submodule.mem_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact (isFiniteVector_harrisCompactFactor_iff P hχ _).2 y.prop
  exact (mem_carrier P S x).1 (mem_compactSubrepresentation_of_mem_closure K₀ P.action
    P.continuous_action μ (isAdmissible_harrisCompactFactor P hχ) S₀ hfin hx
    ((isFiniteVector_harrisCompactFactor_iff P hχ _).2 x.prop))

private theorem differentiates_translate (X : 𝔤₀) (g : G) (x : V) :
    HasDerivAt (fun t : ℝ => P.action (D.pointsExp C (t • X)) (P.action g x.val))
      (P.action g (P.lie ((1 : ℂ) ⊗ₜ[ℝ] (D.realAdjoint g⁻¹ X)) x).val) 0 := by
  have hd := ((P.action g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (P.differentiates (D.realAdjoint g⁻¹ X) x)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change P.action (D.pointsExp C (t • X)) (P.action g x.val) =
    P.action g (P.action (D.pointsExp C (t • D.realAdjoint g⁻¹ X)) x.val)
  have he : D.pointsExp C (t • D.realAdjoint g⁻¹ X) =
      g⁻¹ * D.pointsExp C (t • X) * g := by
    rw [← LinearMap.map_smul, pointsExp_realAdjoint D C, inv_inv]
  rw [he, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    ← mul_assoc g, mul_inv_cancel_left]

private theorem continuous_lie_real (x : V) :
    Continuous (fun X : 𝔤₀ => (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : IsModuleTopology ℝ (ℝ ⊗[ℚ] A) := ⟨rfl⟩
  let L : 𝔤₀ →ₗ[ℝ] P.Space :=
    { toFun := fun X => (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space)
      map_add' := by
        intro X Y
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, Submodule.coe_add]
      map_smul' := by
        intro t X
        have ht : (1 : ℂ) ⊗ₜ[ℝ] (t • X) = (t : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
          rw [TensorProduct.tmul_smul]
          rfl
        simp only [ht, map_smul]
        rfl }
  let j : 𝔤₀ →ₗ[ℝ] (ℝ ⊗[ℚ] A) :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨L', hL'⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hL : Continuous (L.comp L') := IsModuleTopology.continuous_of_linearMap _
  exact (hL.comp continuous_subtype_val).congr fun X =>
    congrArg L (LinearMap.congr_fun hL' X)

include hU in
private theorem skew_lie_of_mem_ker (X : LinearMap.ker ν') (x y : V) :
    ⟪(P.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val) x : P.Space), (y : P.Space)⟫_ℂ =
      -⟪(x : P.Space), (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val) y : P.Space)⟫_ℂ := by
  have hd := (P.differentiates X.val x).inner ℂ (P.differentiates X.val y)
  have he : (fun t : ℝ => ⟪P.action (D.pointsExp C (t • X.val)) x.val,
      P.action (D.pointsExp C (t • X.val)) y.val⟫_ℂ) = fun _ => ⟪x.val, y.val⟫_ℂ := by
    funext t
    let g : normOne σ := ⟨D.pointsExp C (t • X.val), by
      change multiplier σ (D.pointsExp C (t • X : LinearMap.ker ν').val) ^ 2 = 1
      rw [multiplier_pointsExp_of_ker D C (t • X), one_pow]⟩
    exact hU g _ _
  rw [he, zero_smul, D.pointsExp_zero C, map_one, one_apply_eq_self, one_apply_eq_self] at hd
  have hz : ⟪x.val, (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val) y).val⟫_ℂ +
      ⟪(P.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val) x).val, y.val⟫_ℂ = 0 :=
    hd.unique (hasDerivAt_const (0 : ℝ) _)
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)

include hχ hU in
private theorem closure_invariant_multiplierOne (S : Submodule ℂ V)
    (hS : PlaceComponent.IsStable P.compactAction P.lie S) (g : G) (hg : multiplier σ g = 1)
    (x : P.Space) (hx : x ∈ (carrier P S).topologicalClosure) :
    P.action g x ∈ (carrier P S).topologicalClosure := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := (σ).points_t2Space ℝ
  let : CompactSpace K₀ := compactSpace_harrisCompactFactor D C
  let : MeasurableSpace K₀ := borel K₀
  let : BorelSpace K₀ := ⟨rfl⟩
  let μ : Measure K₀ := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let W := (carrier P S).topologicalClosure
  let : CompleteSpace W := (carrier P S).isClosed_topologicalClosure.completeSpace_coe
  let B := W.starProjection
  let R := normCompactRepresentation K₀ P.action
  let Vf := (FiniteVectors.subrepresentation R).toSubmodule
  have hfin (x : P.Space) : x ∈ Vf ↔ x ∈ V := isFiniteVector_harrisCompactFactor_iff P hχ x
  have hWK (k : K₀) (x : P.Space) (hx : x ∈ W) : R k x ∈ W := by
    refine map_mem_closure (P.action k.val).continuous hx ?_
    intro z hz
    change z ∈ carrier P S at hz
    change R k z ∈ carrier P S
    rw [carrier, Submodule.mem_map] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := hz
    let k' : K∞ := ⟨k.val, k.prop.1⟩
    exact ⟨P.compactAction k' y, hS.1 k' y hy, rfl⟩
  have hnorm (k : K₀) (x : P.Space) : ‖R k x‖ = ‖x‖ := by
    let g : normOne σ := ⟨k.val, by change multiplier σ k.val ^ 2 = 1; rw [k.prop.2, one_pow]⟩
    have he : ‖R k x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re (hU g x x)
    nlinarith [norm_nonneg (R k x), norm_nonneg x]
  let Bfin : R.IntertwiningMap R := B.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Langlands.Analysis.starProjection_map_of_invariant R hnorm W hWK)
  have hBf (x : V) : B x.val ∈ V := (hfin _).1 ((show IsFiniteVector R x.val from
    (hfin _).2 x.prop).map Bfin)
  have hBcomm (X : LinearMap.ker ν') (x : V) :
      B (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val) x).val =
        (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val) ⟨B x.val, hBf x⟩).val := by
    let bx : V := ⟨B x.val, hBf x⟩
    let a := P.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val)
    have hb : bx ∈ S := finite_mem_of_mem_closure P hχ S hS bx (W.starProjection_apply_mem _)
    refine W.eq_starProjection_of_mem_of_inner_eq_zero
      ((carrier P S).le_topologicalClosure ((mem_carrier P S _).2 (hS.2 _ _ hb))) ?_
    intro y hy
    refine closure_minimal (s := (carrier P S : Set P.Space))
      (t := {y | ⟪(a x : P.Space) - (a bx : P.Space), y⟫_ℂ = 0}) ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hy
    intro w hw
    change w ∈ carrier P S at hw
    rw [carrier, Submodule.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hzero := W.starProjection_inner_eq_zero x.val (a z).val
      ((carrier P S).le_topologicalClosure ((mem_carrier P S _).2 (hS.2 _ _ hz)))
    change ⟪x.val - bx.val, (a z).val⟫_ℂ = 0 at hzero
    change ⟪(a x : P.Space) - (a bx : P.Space), z.val⟫_ℂ = 0
    rw [inner_sub_left] at hzero ⊢
    rw [skew_lie_of_mem_ker P hU X x z, skew_lie_of_mem_ker P hU X bx z,
      sub_eq_zero.mp hzero, sub_self]
  have hcomm (X : LinearMap.ker ν') (t : ℝ) (x : P.Space) :
      B (P.action (D.pointsExp C (t • X.val)) x) = P.action (D.pointsExp C (t • X.val)) (B x) := by
    refine commute_oneParameter_of_compactFinite P.action P.continuous_action
      (fun s => D.pointsExp C (s • X.val)) (continuous_pointsExp_smul D C X.val)
      (by rw [zero_smul, D.pointsExp_zero C]) (pointsExp_smul_add D C X.val) K₀ μ
      (dense_harrisCompactFactor_finiteWeights D C) B ?_ ?_ t x
    · intro z hz y hy
      let zf : V := ⟨z, (hfin _).1 hz⟩
      rw [hy.unique (P.differentiates X.val zf), hBcomm X zf]
      exact P.differentiates X.val ⟨B z, hBf zf⟩
    · intro z hz s
      let zf : V := ⟨z, (hfin _).1 hz⟩
      let q (k : K₀) := k.val * D.pointsExp C (s • X.val)
      have hq : Continuous q := continuous_subtype_val.mul continuous_const
      let d (k : K₀) := (P.lie ((1 : ℂ) ⊗ₜ[ℝ] D.realAdjoint (q k)⁻¹ X.val) zf).val
      have hd : Continuous d := (continuous_lie_real P zf).comp
        ((continuous_realAdjoint_fixed D X.val).comp hq.inv)
      refine ⟨⟨fun k => P.action (q k) (d k), P.continuous_action.comp (hq.prodMk hd)⟩, fun k => ?_⟩
      change HasDerivAt (fun t => P.action (D.pointsExp C (t • X.val))
        (P.action k.val (P.action (D.pointsExp C (s • X.val)) z))) (P.action (q k) (d k)) 0
      rw [← mul_apply_eq_comp, ← map_mul]
      exact differentiates_translate P X.val (q k) zf
  let T : Subgroup G :=
    { carrier := {g | Commute B (P.action g)}
      one_mem' := by change Commute B (P.action 1); rw [map_one]; exact Commute.one_right B
      mul_mem' {p q} hp hq := by
        change Commute B (P.action (p * q))
        rw [map_mul]
        exact hp.mul_right hq
      inv_mem' {p} hp := by
        change Commute B (P.action p) at hp
        change Commute B (P.action p⁻¹)
        have he : B * P.action p⁻¹ * P.action p = P.action p⁻¹ * B * P.action p := by
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, mul_assoc, hp.eq,
            ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
        exact ((P.action.toHomUnits p).isUnit.mul_right_cancel he) }
  have hc : Commute B (P.action g) :=
    multiplier_eq_one_mem_of_exp D C T
      (fun X => ContinuousLinearMap.ext fun y => by
        simpa only [one_smul, mul_apply_eq_comp] using hcomm X 1 y) hg
  have he := congrArg (fun L : P.Space →L[ℂ] P.Space => L x) hc.eq
  change B (P.action g x) = P.action g (B x) at he
  have hb : B x = x := W.starProjection_eq_self_iff.mpr hx
  rw [hb] at he
  exact he ▸ W.starProjection_apply_mem (P.action g x)

include hχ hU in
private theorem closure_invariant_multiplierPositive (S : Submodule ℂ V)
    (hS : PlaceComponent.IsStable P.compactAction P.lie S) (g : G) (hg : 0 < (multiplier σ g : ℝ))
    (x : P.Space) (hx : x ∈ (carrier P S).topologicalClosure) :
    P.action g x ∈ (carrier P S).topologicalClosure := by
  let g₁ := (normalized σ g).val
  have hg₁ : multiplier σ g₁ = 1 := by
    change (multiplier σ ((scalarPoint σ (scale σ g))⁻¹ * g)) = 1
    rw [map_mul, map_inv, multiplier_scalarPoint]
    apply Units.ext
    push_cast
    change ((Real.sqrt |(multiplier σ g : ℝ)|) ^ 2)⁻¹ * (multiplier σ g : ℝ) = 1
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hg, inv_mul_cancel₀ hg.ne']
  have h := closure_invariant_multiplierOne P hχ hU S hS g₁ hg₁ x hx
  have hz : P.action (scalarPoint σ (scale σ g)) (P.action g₁ x) =
      (χ (scalarCentral σ (scale σ g)) : ℂ) • P.action g₁ x :=
    hχ (scalarCentral σ (scale σ g)) (P.action g₁ x)
  rw [← scalarPoint_mul_normalized σ g, map_mul, mul_apply_eq_comp, hz]
  exact Submodule.smul_mem _ _ h

private theorem closure_eq_top_of_invariant (S : Submodule ℂ V) (hne : S ≠ ⊥)
    (hinv : ∀ (g : G), ∀ x ∈ (carrier P S).topologicalClosure,
      P.action g x ∈ (carrier P S).topologicalClosure) :
    (carrier P S).topologicalClosure = ⊤ := by
  rcases P.irreducible.2 _ (carrier P S).isClosed_topologicalClosure hinv with h | h
  · exfalso
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hc := (carrier P S).le_topologicalClosure ((mem_carrier P S x).2 hx)
    rw [h, Submodule.mem_bot] at hc
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hc)
  · exact h

private theorem irreducible_of_equiv
    {K M N L : Type*} [Group K] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [LieRing L] [LieAlgebra ℂ L]
    {r : Representation ℂ K M} {p : L →ₗ⁅ℂ⁆ Module.End ℂ M}
    {r' : Representation ℂ K N} {p' : L →ₗ⁅ℂ⁆ Module.End ℂ N}
    (e : M ≃ₗ[ℂ] N) (heK : ∀ k x, e (r k x) = r' k (e x))
    (heL : ∀ X x, e (p X x) = p' X (e x)) (h : IsIrreducibleGKModule r p) :
    IsIrreducibleGKModule r' p' := by
  let : Nontrivial M := h.1
  refine ⟨e.injective.nontrivial, fun T hTK hTL => ?_⟩
  let U := T.comap e.toLinearMap
  have hu : U = ⊥ ∨ U = ⊤ := h.2 U
    (fun k x hx => by
      change e (r k x) ∈ T
      rw [heK]
      exact hTK k _ hx)
    (fun X x hx => by
      change e (p X x) ∈ T
      rw [heL]
      exact hTL X _ hx)
  have he : U.map e.toLinearMap = T := Submodule.map_comap_eq_of_surjective e.surjective _
  rcases hu with hu | hu
  · left
    rw [← he, hu, Submodule.map_bot]
  · right
    rw [← he, hu, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

include hχ hU in
private theorem exists_irreducible_stable :
    ∃ (S : Submodule ℂ V) (hS : PlaceComponent.IsStable P.compactAction P.lie S),
      IsIrreducibleGKModule (restrictCompactAction P.compactAction S hS.1)
        (restrictLieAction P.lie S hS.2) := by
  obtain ⟨M, hM, hM', r, p, _, hirr, _, f, hf, hfK, hfL⟩ := harrisGKSubmodule D C P hU χ hχ
  let : AddCommGroup M := hM
  let : Module ℂ M := hM'
  let S := LinearMap.range f
  have hS : PlaceComponent.IsStable P.compactAction P.lie S := by
    constructor
    · rintro k _ ⟨x, rfl⟩
      exact ⟨r k x, hfK k x⟩
    · rintro X _ ⟨x, rfl⟩
      exact ⟨p X x, hfL X x⟩
  refine ⟨S, hS, irreducible_of_equiv (LinearEquiv.ofInjective f hf) ?_ ?_ hirr⟩
  · exact fun k x => Subtype.ext (hfK k x)
  · exact fun X x => Subtype.ext (hfL X x)

include hχ hU in
/-- When all multipliers are positive, an irreducible stable compact-finite
summand has the entire Hilbert space as its closure. -/
theorem harrisPositivePacketSummand (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    ∃ (S : Submodule ℂ V) (hS : PlaceComponent.IsStable P.compactAction P.lie S),
      IsIrreducibleGKModule (restrictCompactAction P.compactAction S hS.1)
        (restrictLieAction P.lie S hS.2) ∧ harrisSummandClosure P S = ⊤ := by
  obtain ⟨S, hS, hSirr⟩ := exists_irreducible_stable P hχ hU
  have hne : S ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hSirr.1
  refine ⟨S, hS, hSirr, closure_eq_top_of_invariant P S hne fun g => ?_⟩
  exact closure_invariant_multiplierPositive P hχ hU S hS g (D.realMultiplier_positive C hr g)

include hχ hU in
private theorem decompose_positive_case (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    ∃ (S : Fin (componentCount σ) → Submodule ℂ V)
      (hK : ∀ j (k : K∞), ∀ x ∈ S j, P.compactAction k x ∈ S j)
      (hL : ∀ j (X : 𝔤), ∀ x ∈ S j, P.lie X x ∈ S j),
      DirectSum.IsInternal S ∧
        ∀ j, IsIrreducibleGKModule (restrictCompactAction P.compactAction (S j) (hK j))
          (restrictLieAction P.lie (S j) (hL j)) := by
  obtain ⟨S, hS, hSirr, hClosure⟩ := harrisPositivePacketSummand P hχ hU hr
  have ht : S = ⊤ := by
    rw [_root_.eq_top_iff]
    exact fun x _ => finite_mem_of_mem_closure P hχ S hS x (by
      change x.val ∈ harrisSummandClosure P S
      rw [hClosure]
      exact Submodule.mem_top)
  rw [harrisKottwitzComponentCount D C hr]
  refine ⟨fun _ => S, fun _ => hS.1, fun _ => hS.2, ?_, fun _ => hSirr⟩
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_subsingleton _) (by simp [ht])

section RankTwo

open HarrisRankTwo

variable {D₂ : CentralSimpleUnitaryData E F A 2}
  {C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ}
  (P₂ : RealRepresentation.{u,v,w,h} D₂ C₂)
  (hone : ∀ τ : E →+* ℝ, τ = C₂.distinguished)
  (hU₂ : P₂.IsUnitaryOnNormOne)

local notation "V₂" => P₂.finitePart.toSubmodule
local notation "Hπ" => P₂.lie (cartan D₂ C₂)
local notation "Eπ" => P₂.lie (raising D₂ C₂)
local notation "Fπ" => P₂.lie (lowering D₂ C₂)

include hone hU₂ in
/-- The Cartan operator of the actual rank-two representation is symmetric. -/
theorem cartan_symmetric : (Hπ).IsSymmetric := by
  intro x y
  have hs := skew_lie_of_mem_ker P₂ hU₂ (compactDirection D₂ C₂ hone) x y
  rw [compactDirection_tmul, map_smul] at hs
  change ⟪Complex.I • Hπ x, y⟫_ℂ = -⟪x, Complex.I • Hπ y⟫_ℂ at hs
  rw [inner_smul_left, inner_smul_right, Complex.conj_I, neg_mul, neg_inj] at hs
  exact mul_left_cancel₀ Complex.I_ne_zero hs

include hone hU₂ in
private theorem root_adjoint (x y : V₂) :
    ⟪Eπ x, y⟫_ℂ = -⟪x, Fπ y⟫_ℂ := by
  have hs := skew_lie_of_mem_ker P₂ hU₂ (rootSumDirection D₂ C₂ hone) x y
  have hd := skew_lie_of_mem_ker P₂ hU₂ (rootDiffDirection D₂ C₂ hone) x y
  rw [rootSumDirection_tmul, map_add] at hs
  rw [rootDiffDirection_tmul, map_smul, map_sub] at hd
  change ⟪Eπ x + Fπ x, y⟫_ℂ = -⟪x, Eπ y + Fπ y⟫_ℂ at hs
  change ⟪Complex.I • (Eπ x - Fπ x), y⟫_ℂ =
      -⟪x, Complex.I • (Eπ y - Fπ y)⟫_ℂ at hd
  rw [inner_add_left, inner_add_right] at hs
  rw [inner_smul_left, inner_smul_right, Complex.conj_I, neg_mul, neg_inj] at hd
  have hd' := mul_left_cancel₀ Complex.I_ne_zero hd
  rw [inner_sub_left, inner_sub_right] at hd'
  linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hd'

include hone in
private theorem casimir_scalar {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (ρ : (D₂.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    (hρ : IsIrreducibleCoefficient D₂ ρ) (hinf : HasDualInfinitesimalCharacter D₂ C₂ ρ P₂) :
    ∃ c : ℂ, 0 ≤ c.re ∧ Hπ * Hπ + (2 : ℂ) • (Eπ * Fπ + Fπ * Eπ) = c • 1 := by
  let t := triple D₂ C₂
  have hspan (X : D₂.complexLieAlgebra) : ∃ (z : D₂.complexLieAlgebra) (a b c : ℂ),
      X = z + a • cartan D₂ C₂ + b • raising D₂ C₂ + c • lowering D₂ C₂ ∧
        ∀ Y : D₂.complexLieAlgebra, ⁅z, Y⁆ = 0 := by
    obtain ⟨a, b, c, z, hz, rfl⟩ := exists_traceZero_add_central D₂ C₂ hone X
    exact ⟨z, a, b, c, by abel, hz⟩
  let Ω := casimir (cartan D₂ C₂) (raising D₂ C₂) (lowering D₂ C₂)
  obtain ⟨c, hdual, hπ⟩ := hinf ⟨Ω, casimir_mem_center t hspan⟩
  let : Module.Finite L W := harrisIrreducibleCoefficientFinite D₂ ρ hρ
  let : Nontrivial (ℂ ⊗[L] W) := by
    let s := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
    let : Representation.IsIrreducible s := hρ
    exact (Submodule.nontrivial_iff ℂ).mp
      (Subrepresentation.toSubmodule_injective (ρ := s)).nontrivial
  exact ⟨c, casimir_scalar_nonneg t _ hdual, (lift_casimir P₂.lie).symm.trans hπ⟩

include hone in
/-- A nonzero stable subspace contains a real Cartan weight vector, found
in the finite-dimensional compact orbit span of a vector. -/
theorem exists_weight_in_stable (hH : (Hπ).IsSymmetric)
    (S : Submodule ℂ V₂)
    (hS : PlaceComponent.IsStable P₂.compactAction P₂.lie S) (hne : S ≠ ⊥) :
    ∃ r : ℝ, ∃ x ∈ S, x ≠ 0 ∧ Hπ x = (r : ℂ) • x := by
  obtain ⟨x, hx, hxne⟩ := S.ne_bot_iff.mp hne
  let r := P₂.linearAction.comp (Subgroup.subtype (D₂.archimedeanCentralizer C₂))
  let j : P₂.compactAction.IntertwiningMap r :=
    { toLinearMap := (V₂).subtype
      isIntertwining' := fun _ => rfl }
  let U := orbitSpan P₂.compactAction x
  let W := orbitSpan r x.val
  have hj : U.map j.toLinearMap = W := map_orbitSpan j x
  let : FiniteDimensional ℂ W := x.prop
  let : FiniteDimensional ℂ U := (isFiniteVector_map_iff j Subtype.val_injective x).mp x.prop
  have hu : U ≤ S := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hS.1 k x hx)
  have hxu : x ∈ U := self_mem_orbitSpan P₂.compactAction x
  have hHu (y : V₂) (hy : y ∈ U) : Hπ y ∈ U := by
    let X := (compactDirection D₂ C₂ hone).val
    have hy' : y.val ∈ W := hj ▸ Submodule.mem_map_of_mem hy
    have hWy (t : ℝ) : P₂.action (D₂.pointsExp C₂ (t • X)) y.val ∈ W := by
      let k : D₂.archimedeanCentralizer C₂ := ⟨_, exp_compactDirection_mem D₂ C₂ hone t⟩
      exact (orbitSubrepresentation r x.val).apply_mem_toSubmodule k hy'
    have hd := P₂.differentiates X y
    have hp := (W.starProjection.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have hp' := hp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (W.starProjection_eq_self_iff.mpr (hWy t)).symm)
    have he := hp'.unique hd
    have hmem : (P₂.lie ((1 : ℂ) ⊗ₜ[ℝ] X) y).val ∈ W :=
      W.starProjection_eq_self_iff.mp he
    change (P₂.lie ((1 : ℂ) ⊗ₜ[ℝ] (compactDirection D₂ C₂ hone).val) y).val ∈ W at hmem
    rw [compactDirection_tmul, map_smul] at hmem
    have hh : (Hπ y).val ∈ W := by
      have hm := W.smul_mem Complex.I⁻¹ hmem
      change Complex.I⁻¹ • (Complex.I • (Hπ y).val) ∈ W at hm
      rwa [smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul] at hm
    apply (mem_carrier P₂ U (Hπ y)).mp
    change (Hπ y).val ∈ U.map j.toLinearMap
    rwa [hj]
  obtain ⟨r, y, hy, hyne, hyw⟩ :=
    exists_weight_vector hH U (fun h => hxne ((Submodule.mem_bot ℂ).mp (h ▸ hxu))) hHu
  exact ⟨r, y, hu hy, hyne, hyw⟩

local notation "Pos" => weightSpan Hπ (0 < ·)
local notation "Neg" => weightSpan Hπ (· < 0)

private theorem lie_root_comm : Eπ * Fπ - Fπ * Eπ = Hπ := by
  simpa only [(triple D₂ C₂).lie_e_f, LieRing.of_associative_ring_bracket] using
    (P₂.lie.map_lie (raising D₂ C₂) (lowering D₂ C₂)).symm

private theorem raising_weight {r : ℝ} {x : V₂} (hx : Hπ x = (r : ℂ) • x) :
    Hπ (Eπ x) = ((r + 2 : ℝ) : ℂ) • Eπ x := by
  refine weight_shift (d := 2) ?_ hx
  simpa only [(triple D₂ C₂).lie_h_e_smul ℂ, map_smul, Complex.ofReal_ofNat,
    LieRing.of_associative_ring_bracket] using
    (P₂.lie.map_lie (cartan D₂ C₂) (raising D₂ C₂)).symm

private theorem lowering_weight {r : ℝ} {x : V₂} (hx : Hπ x = (r : ℂ) • x) :
    Hπ (Fπ x) = ((r - 2 : ℝ) : ℂ) • Fπ x := by
  refine weight_shift (d := -2) ?_ hx
  simpa only [(triple D₂ C₂).lie_lie_smul_f ℂ, map_neg, map_smul, neg_smul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, LieRing.of_associative_ring_bracket] using
    (P₂.lie.map_lie (cartan D₂ C₂) (lowering D₂ C₂)).symm

include hone in
private theorem weightSpan_stable {p : ℝ → Prop}
    (he : ∀ x ∈ weightSpan Hπ p, Eπ x ∈ weightSpan Hπ p)
    (hf : ∀ x ∈ weightSpan Hπ p, Fπ x ∈ weightSpan Hπ p) :
    PlaceComponent.IsStable P₂.compactAction P₂.lie (weightSpan Hπ p) := by
  constructor
  · intro k
    apply mapsTo_weightSpan
    intro r hr x hx
    apply mem_weightSpan hr
    have hk := P₂.isGKModule.2.2.2 k (cartan D₂ C₂) x
    change P₂.compactAction k (Hπ x) =
      P₂.lie (D₂.complexAdjoint k.val (cartan D₂ C₂)) (P₂.compactAction k x) at hk
    rw [adjoint_cartan_of_mem D₂ C₂ hone, hx, map_smul] at hk
    exact hk.symm
  · have hh : ∀ x ∈ weightSpan Hπ p, Hπ x ∈ weightSpan Hπ p :=
      mapsTo_weightSpan fun r hr x hx => hx ▸ (weightSpan Hπ p).smul_mem (r : ℂ)
        (mem_weightSpan hr hx)
    intro X x hx
    obtain ⟨a, b, c, z, hz, rfl⟩ := exists_traceZero_add_central D₂ C₂ hone X
    have hz' : Hπ * P₂.lie z - P₂.lie z * Hπ = (0 : ℂ) • P₂.lie z := by
      have h := P₂.lie.map_lie (cartan D₂ C₂) z
      rw [← lie_skew (cartan D₂ C₂) z, hz, neg_zero, map_zero,
        LieRing.of_associative_ring_bracket] at h
      simpa only [zero_smul] using h.symm
    have hm : P₂.lie z x ∈ weightSpan Hπ p := mapsTo_weightSpan (R := P₂.lie z)
      (fun r hr y hy => mem_weightSpan hr (by simpa only [add_zero] using weight_shift hz' hy)) x hx
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact (weightSpan Hπ p).add_mem ((weightSpan Hπ p).add_mem
      ((weightSpan Hπ p).add_mem ((weightSpan Hπ p).smul_mem a (hh x hx))
        ((weightSpan Hπ p).smul_mem b (he x hx))) ((weightSpan Hπ p).smul_mem c (hf x hx))) hm

include hone hU₂ in
private theorem sign_spans_stable {c : ℂ} (hc : 0 ≤ c.re)
    (hcas : Hπ * Hπ + (2 : ℂ) • (Eπ * Fπ + Fπ * Eπ) = c • 1) :
    PlaceComponent.IsStable P₂.compactAction P₂.lie Pos ∧
      PlaceComponent.IsStable P₂.compactAction P₂.lie Neg := by
  have hnorm {r : ℝ} {x : V₂} (hx : Hπ x = (r : ℂ) • x) :=
    root_norms (root_adjoint P₂ hone hU₂) (lie_root_comm P₂) hcas hx
  constructor
  · apply weightSpan_stable P₂ hone
    · exact mapsTo_weightSpan fun r hr x hx =>
        mem_weightSpan (show 0 < r + 2 by linarith) (raising_weight P₂ hx)
    · apply mapsTo_weightSpan
      intro r hr x hx
      by_cases hg : 2 < r
      · exact mem_weightSpan (sub_pos.mpr hg) (lowering_weight P₂ hx)
      · have hd : r ^ 2 - 2 * r - c.re ≤ 0 := by
          linarith [mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (le_of_not_gt hg))]
        rw [root_eq_zero hd (hnorm hx).2]
        exact Submodule.zero_mem _
  · apply weightSpan_stable P₂ hone
    · apply mapsTo_weightSpan
      intro r hr x hx
      by_cases hg : r < -2
      · exact mem_weightSpan (show r + 2 < 0 by linarith) (raising_weight P₂ hx)
      · have hd : r ^ 2 + 2 * r - c.re ≤ 0 := by
          linarith [mul_nonpos_of_nonpos_of_nonneg hr.le (show 0 ≤ r + 2 by linarith)]
        rw [root_eq_zero hd (hnorm hx).1]
        exact Submodule.zero_mem _
    · exact mapsTo_weightSpan fun r hr x hx =>
        mem_weightSpan (show r - 2 < 0 by linarith) (lowering_weight P₂ hx)

local notation "σ₂" => D₂.rationalInvolution
local notation "G₂" => AlgebraInvolution.Points σ₂ ℝ
local notation "G₁₂" => ↥(normOne σ₂)

private theorem eq_zero_of_nilpotent_annihilation {μ : Measure G₁₂}
    (hμ : μ.IsHaarMeasure) (hdisc : P₂.IsDiscreteSeries μ) {x : V₂}
    (hx : P₂.lie ((1 : ℂ) ⊗ₜ[ℝ] (nilpotentDirection D₂ C₂ hone).val) x = 0) : x = 0 := by
  by_contra hne
  let : μ.IsHaarMeasure := hμ
  let : Module.Finite ℚ A := D₂.finite_rat
  let X := nilpotentDirection D₂ C₂ hone
  let γ (t : ℝ) : G₁₂ := ⟨D₂.pointsExp C₂ (t • X.val), by
    change multiplier σ₂ (D₂.pointsExp C₂ (t • X).val) ^ 2 = 1
    rw [multiplier_pointsExp_of_ker D₂ C₂ (t • X), one_pow]⟩
  have hγ₀ : γ 0 = 1 := by
    apply Subtype.ext
    change D₂.pointsExp C₂ ((0 : ℝ) • X.val) = 1
    rw [zero_smul, D₂.pointsExp_zero C₂]
  have hγadd (s t : ℝ) : γ (s + t) = γ s * γ t :=
    Subtype.ext (pointsExp_smul_add D₂ C₂ X.val s t)
  have hγinv (t : ℝ) : (γ (-t))⁻¹ = γ t := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hγadd, neg_add_cancel, hγ₀]
  have hd₀ : HasDerivAt (fun t => P₂.action (γ t).val x.val) 0 0 := by
    have hX : P₂.lie ((1 : ℂ) ⊗ₜ[ℝ] X.val) x = 0 := hx
    simpa only [hX, Submodule.coe_zero] using P₂.differentiates X.val x
  have hd (s : ℝ) : HasDerivAt (fun t => P₂.action (γ t).val x.val) 0 s := by
    have ht := ((P₂.action (γ s).val).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd₀
    have ht' : HasDerivAt (fun t => P₂.action (γ s).val (P₂.action (γ t).val x.val))
        0 (s - s) := by
      simpa only [sub_self, map_zero, Function.comp_def, ContinuousLinearMap.coe_restrictScalars']
        using ht
    refine (ht'.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change P₂.action (γ t).val x.val =
      P₂.action (γ s).val (P₂.action (γ (t - s)).val x.val)
    rw [← mul_apply_eq_comp, ← map_mul, ← Subgroup.coe_mul, ← hγadd, add_sub_cancel]
  have hfix (t : ℝ) : P₂.action (γ t).val x.val = x.val := by
    have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa only [hγ₀, Subgroup.coe_one, map_one, one_apply_eq_self] using he
  let φ (g : G₁₂) := ⟪x.val, P₂.action g.val x.val⟫_ℂ
  have hφ : Continuous φ := continuous_const.inner
    (P₂.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  have hφinv (t : ℝ) (g : G₁₂) : φ (γ t * g) = φ g := by
    change ⟪x.val, P₂.action ((γ t).val * g.val) x.val⟫_ℂ = _
    rw [map_mul, mul_apply_eq_comp]
    exact (by rw [hfix t] : ⟪P₂.action (γ t).val x.val,
      P₂.action (γ t).val (P₂.action g.val x.val)⟫_ℂ = _).symm.trans
        (hdisc.1 (γ t) x.val (P₂.action g.val x.val))
  have hnorm : 0 < ‖φ 1‖₊ := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have he : φ 1 = 0 := nnnorm_eq_zero.mp hz
    change ⟪x.val, P₂.action 1 x.val⟫_ℂ = 0 at he
    rw [map_one, one_apply_eq_self] at he
    exact hne (Subtype.ext (inner_self_eq_zero.mp he))
  let ε : ℝ≥0 := ‖φ 1‖₊ / 2
  have hε : 0 < ε := div_pos hnorm (by norm_num)
  let B : Set G₁₂ := {g | ε < ‖φ g‖₊}
  have hB : IsOpen B := isOpen_lt continuous_const hφ.nnnorm
  have hB₁ : 1 ∈ B := div_lt_self hnorm (by norm_num)
  let entry (g : G₁₂) := pointMatrices D₂ C₂ g.val C₂.distinguished 0 1
  have hentry : Continuous entry :=
    (continuous_apply 1).comp ((continuous_apply 0).comp
      ((continuous_apply C₂.distinguished).comp
        ((continuous_pointMatrices D₂ C₂).comp continuous_subtype_val)))
  have hentry₁ : entry 1 = 0 := by
    change pointMatrices D₂ C₂ 1 C₂.distinguished 0 1 = 0
    rw [pointMatrices_one, Pi.one_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hentryγ (t : ℝ) : entry (γ t) = (t : ℂ) := exp_nilpotentDirection_entry D₂ C₂ hone t
  have hnear : {p : G₁₂ × G₁₂ | ‖entry (p.1 * p.2⁻¹)‖ < 1} ∈ 𝓝 (1, 1) := by
    apply (isOpen_lt (hentry.comp (continuous_fst.mul continuous_snd.inv)).norm
      continuous_const).mem_nhds
    change ‖entry (1 * (1 : G₁₂)⁻¹)‖ < 1
    rw [inv_one, mul_one, hentry₁, _root_.norm_zero]
    exact zero_lt_one
  obtain ⟨U, hU, W, hW, hsmall⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨N, hNsub, hN, hN₁⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hU hW) (hB.mem_nhds hB₁))
  let T (n : ℕ) : Set G₁₂ := (fun g => γ (-(n : ℝ)) * g) ⁻¹' N
  have hdis : Pairwise (fun m n => Disjoint (T m) (T n)) := by
    intro m n hmn
    refine disjoint_left.mpr fun g hm hn => ?_
    have hb := hsmall
      (show (γ (-(m : ℝ)) * g, γ (-(n : ℝ)) * g) ∈ U ×ˢ W from
        ⟨(hNsub hm).1.1, (hNsub hn).1.2⟩)
    change ‖entry ((γ (-(m : ℝ)) * g) * (γ (-(n : ℝ)) * g)⁻¹)‖ < 1 at hb
    have he : (γ (-(m : ℝ)) * g) * (γ (-(n : ℝ)) * g)⁻¹ = γ ((n : ℝ) - m) := by
      calc
        _ = γ (-(m : ℝ)) * (γ (-(n : ℝ)))⁻¹ := by group
        _ = _ := by rw [hγinv, ← hγadd, sub_eq_neg_add]
    rw [he, hentryγ, Complex.norm_real, Real.norm_eq_abs] at hb
    have hi : (1 : ℤ) ≤ |(n : ℤ) - m| := Int.one_le_abs (by omega)
    exact (not_lt_of_ge (by exact_mod_cast hi)) hb
  have hmass : μ (⋃ n, T n) = ∞ := by
    rw [measure_iUnion hdis fun n => (hN.preimage (continuous_const.mul continuous_id)).measurableSet]
    simp only [T, measure_preimage_mul]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (hN.measure_pos μ ⟨1, hN₁⟩).ne'
  have hinc : (⋃ n, T n) ⊆ {g | ε ≤ ‖φ g‖₊} := by
    intro g hg
    obtain ⟨n, hn⟩ := mem_iUnion.mp hg
    have hb := (hNsub hn).2
    change ε < ‖φ (γ (-(n : ℝ)) * g)‖₊ at hb
    rw [hφinv] at hb
    exact hb.le
  have hlp : MemLp φ 2 μ := hdisc.2 x x
  have hfinite := hlp.meas_ge_lt_top (by norm_num) (by simp) hε.ne'
  have hle := measure_mono (μ := μ) hinc
  rw [hmass] at hle
  exact not_lt_of_ge hle hfinite

include hone hU₂ in
private theorem no_zero_weight {c : ℂ} (hc : 0 ≤ c.re)
    (hcas : Hπ * Hπ + (2 : ℂ) • (Eπ * Fπ + Fπ * Eπ) = c • 1)
    {μ : Measure G₁₂} (hμ : μ.IsHaarMeasure) (hdisc : P₂.IsDiscreteSeries μ)
    {x : V₂} (hx : Hπ x = 0) : x = 0 := by
  have hw : Hπ x = ((0 : ℝ) : ℂ) • x := by simpa only [Complex.ofReal_zero, zero_smul] using hx
  obtain ⟨he, hf⟩ := root_norms (root_adjoint P₂ hone hU₂) (lie_root_comm P₂) hcas hw
  have hd₁ : (0 : ℝ) ^ 2 + 2 * 0 - c.re ≤ 0 := by linarith
  have hd₂ : (0 : ℝ) ^ 2 - 2 * 0 - c.re ≤ 0 := by linarith
  apply eq_zero_of_nilpotent_annihilation P₂ hone hμ hdisc
  simp only [nilpotentDirection_tmul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hx, root_eq_zero hd₁ he, root_eq_zero hd₂ hf, smul_zero, add_zero]

local notation "K₂" => D₂.archimedeanCentralizer C₂
local notation "𝔤₂" => D₂.complexLieAlgebra
local notation "s" => swapPoint D₂ C₂ hone

private theorem swap_sq : s * s = 1 := by
  simpa only [swapPoint_inv] using mul_inv_cancel s

private def swapCompact (k : K₂) : K₂ :=
  ⟨s * k.val * s, swap_conjugate_mem D₂ C₂ hone k⟩

private theorem compact_action_swap (k : K₂) (x : P₂.Space) :
    P₂.action k.val (P₂.action s x) = P₂.action s (P₂.action (swapCompact hone k).val x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  change P₂.action (k.val * s) x = P₂.action (s * (s * k.val * s)) x
  rw [← mul_assoc, ← mul_assoc, swap_sq hone, one_mul]

private def swapFinite : Module.End ℂ V₂ :=
  ((P₂.action s).toLinearMap.comp (V₂).subtype).codRestrict V₂ fun x => by
    let r := P₂.linearAction.comp (Subgroup.subtype K₂)
    let W := (orbitSpan r x.val).map (P₂.action s).toLinearMap
    let : Module.Finite ℂ (orbitSpan r x.val) := x.prop
    have hW : orbitSpan r (P₂.action s x.val) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      refine ⟨r (swapCompact hone k) x.val, action_mem_orbitSpan r _ _, ?_⟩
      exact (compact_action_swap P₂ hone k x.val).symm
    exact Module.Finite.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)

local notation "Q" => swapFinite P₂ hone

private theorem swap_involutive : Function.Involutive Q := by
  intro x
  apply Subtype.ext
  change P₂.action s (P₂.action s x.val) = x.val
  rw [← mul_apply_eq_comp, ← map_mul, swap_sq hone, map_one, one_apply_eq_self]

private theorem swap_compact (k : K₂) (x : V₂) :
    P₂.compactAction k (Q x) = Q (P₂.compactAction (swapCompact hone k) x) :=
  Subtype.ext (compact_action_swap P₂ hone k x.val)

private theorem swap_lie (X : 𝔤₂) (x : V₂) :
    P₂.lie X (Q x) = Q (P₂.lie (D₂.complexAdjoint s X) x) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    have he := (P₂.differentiates X (Q x)).unique (differentiates_translate P₂ X s x)
    rw [swapPoint_inv] at he
    have h₁ : P₂.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (Q x) =
        Q (P₂.lie ((1 : ℂ) ⊗ₜ[ℝ] D₂.realAdjoint s X) x) := Subtype.ext he
    have htmul (Y : D₂.realLieAlgebra) : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [D₂.complexAdjoint_tmul, htmul X, htmul (D₂.realAdjoint s X)]
    simp only [map_smul, LinearMap.smul_apply, h₁]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY]

private theorem swap_weightSpan {p q : ℝ → Prop} (hpq : ∀ r, p r → q (-r)) :
    ∀ x ∈ weightSpan Hπ p, Q x ∈ weightSpan Hπ q := by
  apply mapsTo_weightSpan
  intro r hr x hx
  apply mem_weightSpan (hpq r hr)
  rw [swap_lie P₂ hone, swap_adjoint_cartan, map_neg, LinearMap.neg_apply, hx, map_neg,
    map_smul, Complex.ofReal_neg, neg_smul]

private theorem swap_image_stable (S : Submodule ℂ V₂)
    (hS : PlaceComponent.IsStable P₂.compactAction P₂.lie S) :
    PlaceComponent.IsStable P₂.compactAction P₂.lie (S.map Q) := by
  constructor
  · rintro k _ ⟨x, hx, rfl⟩
    exact ⟨_, hS.1 _ _ hx, (swap_compact P₂ hone k x).symm⟩
  · rintro X _ ⟨x, hx, rfl⟩
    exact ⟨_, hS.2 _ _ hx, (swap_lie P₂ hone X x).symm⟩

private theorem swap_image_irreducible (S : Submodule ℂ V₂)
    (hS : PlaceComponent.IsStable P₂.compactAction P₂.lie S)
    (hirr : IsIrreducibleGKModule (restrictCompactAction P₂.compactAction S hS.1)
      (restrictLieAction P₂.lie S hS.2)) :
    let T := S.map Q
    let hT := swap_image_stable P₂ hone S hS
    IsIrreducibleGKModule (restrictCompactAction P₂.compactAction T hT.1)
      (restrictLieAction P₂.lie T hT.2) := by
  intro T hT
  let e := Submodule.equivMapOfInjective Q (swap_involutive P₂ hone).injective S
  let : Nontrivial S := hirr.1
  refine ⟨e.injective.nontrivial, fun B hBK hBL => ?_⟩
  let U := B.comap e.toLinearMap
  have hU : U = ⊥ ∨ U = ⊤ := hirr.2 U
    (fun k x hx => by
      change e (restrictCompactAction P₂.compactAction S hS.1 k x) ∈ B
      have he : e (restrictCompactAction P₂.compactAction S hS.1 k x) =
          restrictCompactAction P₂.compactAction T hT.1 (swapCompact hone k) (e x) := by
        apply Subtype.ext
        change Q (P₂.compactAction k x.val) = P₂.compactAction (swapCompact hone k) (Q x.val)
        have he := congrArg Q (swap_compact P₂ hone k (Q x.val))
        rw [swap_involutive P₂ hone x.val,
          swap_involutive P₂ hone (P₂.compactAction (swapCompact hone k) (Q x.val))] at he
        exact he
      rw [he]
      exact hBK _ _ hx)
    (fun X x hx => by
      change e (restrictLieAction P₂.lie S hS.2 X x) ∈ B
      have he : e (restrictLieAction P₂.lie S hS.2 X x) =
          restrictLieAction P₂.lie T hT.2 (D₂.complexAdjoint s X) (e x) := by
        apply Subtype.ext
        change Q (P₂.lie X x.val) = P₂.lie (D₂.complexAdjoint s X) (Q x.val)
        have he := congrArg Q (swap_lie P₂ hone X (Q x.val))
        rw [swap_involutive P₂ hone x.val,
          swap_involutive P₂ hone (P₂.lie (D₂.complexAdjoint s X) (Q x.val))] at he
        exact he
      rw [he]
      exact hBL _ _ hx)
  have he : U.map e.toLinearMap = B := Submodule.map_comap_eq_of_surjective e.surjective _
  rcases hU with hU | hU
  · left
    rw [← he, hU, Submodule.map_bot]
  · right
    rw [← he, hU, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

private theorem le_stable_of_mem_irreducible (S W : Submodule ℂ V₂)
    (hS : PlaceComponent.IsStable P₂.compactAction P₂.lie S)
    (hirr : IsIrreducibleGKModule (restrictCompactAction P₂.compactAction S hS.1)
      (restrictLieAction P₂.lie S hS.2))
    (hW : PlaceComponent.IsStable P₂.compactAction P₂.lie W)
    {x : V₂} (hx : x ∈ S) (hxW : x ∈ W) (hne : x ≠ 0) : S ≤ W := by
  let U := W.comap S.subtype
  have hU₀ : U ≠ ⊥ := by
    intro he
    have hmem : (⟨x, hx⟩ : S) ∈ U := hxW
    have hz : (⟨x, hx⟩ : S) = 0 := (Submodule.mem_bot ℂ).mp (by rwa [← he])
    exact hne (congrArg (fun y : S => (y : V₂)) hz)
  have hU := (hirr.2 U (fun k y hy => hW.1 k y.val hy)
    (fun X y hy => hW.2 X y.val hy)).resolve_left hU₀
  intro y hy
  have hm : (⟨y, hy⟩ : S) ∈ U := by
    rw [hU]
    exact Submodule.mem_top
  exact hm

/-- The two rank-two summands occupy opposite Cartan weight signs. Their
Hilbert closures are orthogonal complements and are exchanged by the swap. -/
abbrev HarrisRankTwoSwappedSummandsStatement
    (P₂ : RealRepresentation.{u,v,w,h} D₂ C₂)
    (hone : ∀ τ : E →+* ℝ, τ = C₂.distinguished) : Prop :=
  let positive := weightSpan (P₂.lie (cartan D₂ C₂)) (0 < ·)
  let negative := weightSpan (P₂.lie (cartan D₂ C₂)) (· < 0)
  ∃ (S : Fin 2 → Submodule ℂ P₂.finitePart.toSubmodule)
    (hK : ∀ j (k : K₂), ∀ x ∈ S j, P₂.compactAction k x ∈ S j)
    (hL : ∀ j (X : 𝔤₂), ∀ x ∈ S j, P₂.lie X x ∈ S j),
    DirectSum.IsInternal S ∧
      (∀ j, IsIrreducibleGKModule (restrictCompactAction P₂.compactAction (S j) (hK j))
        (restrictLieAction P₂.lie (S j) (hL j))) ∧
      ((S 0 ≤ positive ∧ S 1 ≤ negative) ∨ (S 0 ≤ negative ∧ S 1 ≤ positive)) ∧
      harrisSummandClosure P₂ (S 1) = (harrisSummandClosure P₂ (S 0))ᗮ ∧
      ∀ x : P₂.Space, P₂.action (swapPoint D₂ C₂ hone) x ∈ harrisSummandClosure P₂ (S 1) ↔
        x ∈ harrisSummandClosure P₂ (S 0)

include hone in
theorem harrisRankTwoSwappedSummands
    {χ₂ : Subgroup.center G₂ →* ℂˣ} (hχ₂ : HasCentralCharacter σ₂ P₂.linearAction χ₂)
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (ρ : (AlgebraInvolution.baseChange σ₂ L).AlgebraicRepresentation W)
    (hρ : IsIrreducibleCoefficient D₂ ρ) (hinf : HasDualInfinitesimalCharacter D₂ C₂ ρ P₂)
    {μ : Measure G₁₂} (hμ : μ.IsHaarMeasure) (hdisc : P₂.IsDiscreteSeries μ) :
    HarrisRankTwoSwappedSummandsStatement P₂ hone := by
  obtain ⟨c, hc, hcas⟩ := casimir_scalar P₂ hone ρ hρ hinf
  have hH := cartan_symmetric P₂ hone hdisc.1
  obtain ⟨hPos, hNeg⟩ := sign_spans_stable P₂ hone hdisc.1 hc hcas
  obtain ⟨S, hS, hSirr⟩ := exists_irreducible_stable P₂ hχ₂ hdisc.1
  have hne : S ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hSirr.1
  obtain ⟨r, x, hx, hxne, hr⟩ := exists_weight_in_stable P₂ hone hH S hS hne
  have hrne : r ≠ 0 := by
    rintro rfl
    exact hxne (no_zero_weight P₂ hone hdisc.1 hc hcas hμ hdisc
      (by simpa only [Complex.ofReal_zero, zero_smul] using hr))
  let T := S.map Q
  have hT := swap_image_stable P₂ hone S hS
  have hSigns : (S ≤ Pos ∧ T ≤ Neg) ∨ (S ≤ Neg ∧ T ≤ Pos) := by
    rcases lt_or_gt_of_ne hrne with hn | hp
    · have hSneg := le_stable_of_mem_irreducible P₂ S Neg hS hSirr hNeg hx
        (mem_weightSpan hn hr) hxne
      have hTpos : T ≤ Pos := by
        rintro _ ⟨y, hy, rfl⟩
        exact swap_weightSpan P₂ hone (fun _ h => neg_pos.mpr h) y (hSneg hy)
      exact Or.inr ⟨hSneg, hTpos⟩
    · have hSpos := le_stable_of_mem_irreducible P₂ S Pos hS hSirr hPos hx
        (mem_weightSpan hp hr) hxne
      have hTneg : T ≤ Neg := by
        rintro _ ⟨y, hy, rfl⟩
        exact swap_weightSpan P₂ hone (fun _ h => neg_neg_of_pos h) y (hSpos hy)
      exact Or.inl ⟨hSpos, hTneg⟩
  have horth : T ≤ Sᗮ := by
    rcases hSigns with ⟨hSpos, hTneg⟩ | ⟨hSneg, hTpos⟩
    · exact hTneg.trans ((weightSpan_le_orthogonal hH fun _ hn hp => lt_asymm hn hp).trans
        (Submodule.orthogonal_le hSpos))
    · exact hTpos.trans ((weightSpan_le_orthogonal hH fun _ hp hn => lt_asymm hp hn).trans
        (Submodule.orthogonal_le hSneg))
  have hdis := S.orthogonal_disjoint.mono_right horth
  have hsup {R : Module.End ℂ V₂}
      (hRS : ∀ y ∈ S, R y ∈ S) (hRT : ∀ y ∈ T, R y ∈ T) :
      ∀ y ∈ S ⊔ T, R y ∈ S ⊔ T := by
    intro y hy
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨R z, hRS z hz, R w, hRT w hw, rfl⟩
  have hstable : PlaceComponent.IsStable P₂.compactAction P₂.lie (S ⊔ T) :=
    ⟨fun k => hsup (hS.1 k) (hT.1 k), fun X => hsup (hS.2 X) (hT.2 X)⟩
  have hswap (y : P₂.Space) (hy : y ∈ (carrier P₂ (S ⊔ T)).topologicalClosure) :
      P₂.action s y ∈ (carrier P₂ (S ⊔ T)).topologicalClosure := by
    apply map_mem_closure (P₂.action s).continuous hy
    rintro _ ⟨y, hy, rfl⟩
    refine (mem_carrier P₂ (S ⊔ T) (Q y)).mpr ?_
    obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, swap_involutive P₂ hone w]
    exact Submodule.mem_sup.mpr ⟨w, hw, Q z, Submodule.mem_map_of_mem hz, add_comm _ _⟩
  have hclosure : (carrier P₂ (S ⊔ T)).topologicalClosure = ⊤ := by
    apply closure_eq_top_of_invariant P₂
    · intro he
      exact hne (le_antisymm (he ▸ le_sup_left) bot_le)
    · intro g y hy
      by_cases hg : 0 < (multiplier σ₂ g : ℝ)
      · exact closure_invariant_multiplierPositive P₂ hχ₂ hdisc.1 _ hstable g hg y hy
      · have hgs : 0 < (multiplier σ₂ (g * s) : ℝ) := by
          rw [map_mul, swapPoint_multiplier, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
          exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hg) (multiplier σ₂ g).ne_zero)
        have he : P₂.action (g * s) (P₂.action s y) = P₂.action g y := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, swap_sq hone, mul_one]
        rw [← he]
        exact closure_invariant_multiplierPositive P₂ hχ₂ hdisc.1 _ hstable _ hgs _ (hswap y hy)
  have htop : S ⊔ T = ⊤ := by
    apply top_unique
    intro x _
    exact finite_mem_of_mem_closure P₂ hχ₂ _ hstable x
      (by rw [hclosure]; exact Submodule.mem_top)
  let W₀ := harrisSummandClosure P₂ S
  let W₁ := harrisSummandClosure P₂ T
  have hle : W₁ ≤ W₀ᗮ := by
    change (carrier P₂ T).topologicalClosure ≤ (carrier P₂ S).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure]
    apply Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rintro _ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact S.inner_right_of_mem_orthogonal hz (horth hy)
  have hboth : W₁ᗮ ⊓ W₀ᗮ = ⊥ := by
    have hcar : carrier P₂ (S ⊔ T) = carrier P₂ S ⊔ carrier P₂ T := Submodule.map_sup _ _ _
    change (carrier P₂ T).topologicalClosureᗮ ⊓ (carrier P₂ S).topologicalClosureᗮ = ⊥
    rw [Submodule.orthogonal_closure, Submodule.orthogonal_closure, inf_comm,
      Submodule.inf_orthogonal, ← hcar, ← Submodule.orthogonal_closure, hclosure,
      Submodule.top_orthogonal_eq_bot]
  let : CompleteSpace W₁ := (carrier P₂ T).isClosed_topologicalClosure.completeSpace_coe
  have hW : W₁ = W₀ᗮ := by
    simpa only [hboth, sup_bot_eq] using Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  have hswapS (x : P₂.Space) (hx : x ∈ W₀) : P₂.action s x ∈ W₁ := by
    apply map_mem_closure (P₂.action s).continuous hx
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_carrier P₂ T (Q y)).mpr (Submodule.mem_map_of_mem hy)
  have hswapT (x : P₂.Space) (hx : x ∈ W₁) : P₂.action s x ∈ W₀ := by
    apply map_mem_closure (P₂.action s).continuous hx
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (mem_carrier P₂ S (Q (Q y))).mpr ((swap_involutive P₂ hone y).symm ▸ hy)
  have hswapW (x : P₂.Space) : P₂.action s x ∈ W₁ ↔ x ∈ W₀ := by
    refine ⟨fun hx => ?_, hswapS x⟩
    have h := hswapT (P₂.action s x) hx
    rw [← mul_apply_eq_comp, ← map_mul, swap_sq hone, map_one, one_apply_eq_self] at h
    exact h
  let summands : Fin 2 → Submodule ℂ V₂ := ![S, T]
  have hSummands (j : Fin 2) : PlaceComponent.IsStable P₂.compactAction P₂.lie (summands j) := by
    fin_cases j
    · exact hS
    · exact hT
  refine ⟨summands, fun j => (hSummands j).1, fun j => (hSummands j).2, ?_, ?_, hSigns, hW, hswapW⟩
  · have hset : (Set.univ : Set (Fin 2)) = {0, 1} := by
      ext j
      fin_cases j <;> simp
    exact (DirectSum.isInternal_submodule_iff_isCompl summands (by decide : (0 : Fin 2) ≠ 1)
      hset).mpr ⟨hdis, codisjoint_iff.mpr htop⟩
  · intro j
    fin_cases j
    · exact hSirr
    · exact swap_image_irreducible P₂ hone S hS hSirr

include C₂ in
private theorem center_multiplier_positive (z : Subgroup.center G₂) :
    0 < (multiplier σ₂ z.val : ℝ) := by
  let e := D₂.realMatrixEquiv C₂
  have hz : e z.val.realElement C₂.distinguished ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Semigroup.mem_center_iff.mpr
    intro x
    have h := (realElement_commute_of_mem_center D₂ C₂ z (e.symm (fun _ => x))).map e
    simpa only [Pi.mul_apply, AlgEquiv.apply_symm_apply] using (congrFun h.eq C₂.distinguished).symm
  rw [Matrix.center_eq_range] at hz
  obtain ⟨c, hc⟩ := hz
  have hzν := ((AlgebraInvolution.baseChange σ₂ ℝ).mem_similitudes_iff z.val.val).mp z.val.prop
  change z.val.realElement * (AlgebraInvolution.baseChange σ₂ ℝ) z.val.realElement =
    algebraMap ℝ (ℝ ⊗[ℚ] A) (multiplier σ₂ z.val : ℝ) at hzν
  have he := congrArg (fun x : ℝ ⊗[ℚ] A => D₂.realMatrixEquiv C₂ x C₂.distinguished) hzν
  simp only [map_mul, Pi.mul_apply, AlgEquiv.commutes, Pi.algebraMap_apply,
    D₂.realMatrixEquiv_involution] at he
  change e z.val.realElement C₂.distinguished * signatureAdjoint 2
    (if C₂.distinguished = C₂.distinguished then 2 - 1 else 2) (e z.val.realElement C₂.distinguished) =
      _ at he
  rw [← hc, Matrix.scalar_apply, signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at he
  have hnorm : Complex.normSq c = (multiplier σ₂ z.val : ℝ) := Complex.ofReal_injective (by
    simpa only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.mul_conj,
      Matrix.algebraMap_matrix_apply, ite_eq_left rfl, ite_true, Complex.coe_algebraMap] using
      congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) he)
  exact lt_of_le_of_ne (hnorm ▸ Complex.normSq_nonneg c) (multiplier σ₂ z.val).ne_zero.symm

include hone in
private theorem rankTwo_component_count : componentCount σ₂ = 2 := by
  let : Module.Finite ℚ A := D₂.finite_rat
  let Z := Subgroup.center G₂
  let q := QuotientGroup.mk' Z
  let cc (g : G₂) := ConnectedComponents.mk (q g)
  let B : Set G₂ := {g | 0 < (multiplier σ₂ g : ℝ)}
  have hν : Continuous (fun g : G₂ => (multiplier σ₂ g : ℝ)) :=
    Units.continuous_val.comp (AlgebraInvolution.Points.continuous_multiplier σ₂ ℝ)
  have hpre : q ⁻¹' (q '' B) = B := by
    ext g
    constructor
    · rintro ⟨k, hk, hkg⟩
      have hz : g / k ∈ Z := QuotientGroup.eq_iff_div_mem.mp hkg.symm
      change 0 < (multiplier σ₂ g : ℝ)
      rw [← div_mul_cancel g k, map_mul, Units.val_mul]
      exact mul_pos (center_multiplier_positive (C₂ := C₂) ⟨g / k, hz⟩) hk
    · intro hg
      exact ⟨g, hg, rfl⟩
  have hclopen : IsClopen (q '' B) := by
    constructor
    · rw [← (QuotientGroup.isQuotientMap_mk Z).isClosed_preimage]
      change IsClosed (q ⁻¹' (q '' B))
      rw [hpre]
      have he : B = {g | 0 ≤ (multiplier σ₂ g : ℝ)} := by
        ext g
        change 0 < (multiplier σ₂ g : ℝ) ↔ 0 ≤ (multiplier σ₂ g : ℝ)
        exact ⟨le_of_lt, fun hg => lt_of_le_of_ne hg (multiplier σ₂ g).ne_zero.symm⟩
      rw [he]
      exact isClosed_le continuous_const hν
    · rw [← (QuotientGroup.isQuotientMap_mk Z).isOpen_preimage]
      change IsOpen (q ⁻¹' (q '' B))
      rw [hpre]
      exact isOpen_lt continuous_const hν
  have hne : cc 1 ≠ cc s := by
    intro he
    have hm : q s ∈ connectedComponent (q 1) := ConnectedComponents.coe_eq_coe'.mp he.symm
    have hq₁ : q 1 ∈ q '' B := ⟨1, by simp [B], rfl⟩
    have hb : s ∈ B := by
      rw [← hpre]
      exact hclopen.connectedComponent_subset hq₁ hm
    change 0 < (multiplier σ₂ s : ℝ) at hb
    rw [swapPoint_multiplier, Units.val_neg, Units.val_one] at hb
    linarith
  have hcc (g k : G₂) (he : multiplier σ₂ g = multiplier σ₂ k) : cc g = cc k := by
    have hker : multiplier σ₂ (k⁻¹ * g) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    obtain ⟨γ, hγ, hγ₀, hγ₁, _⟩ := exists_multiplierOne_curve D₂ C₂ (k⁻¹ * g) hker
    have hcont : Continuous fun t : ℝ => q (k * γ t) :=
      QuotientGroup.continuous_mk.comp (continuous_const.mul hγ)
    apply ConnectedComponents.coe_eq_coe'.mpr
    apply (isConnected_range hcont).subset_connectedComponent
    · exact ⟨0, by simp only [hγ₀, mul_one]⟩
    · exact ⟨1, by simp only [hγ₁, mul_inv_cancel_left]⟩
  change Nat.card (ConnectedComponents (adjointQuotient σ₂)) = 2
  refine Nat.card_eq_two_iff.mpr ⟨cc 1, cc s, hne, Set.eq_univ_of_forall fun δ => ?_⟩
  obtain ⟨δ, rfl⟩ := ConnectedComponents.surjective_coe δ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective δ
  let g₁ := (normalized σ₂ g).val
  have hsq : (multiplier σ₂ g₁ : ℝ) ^ 2 = 1 := by
    have h : multiplier σ₂ g₁ ^ 2 = 1 := (normalized σ₂ g).property
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) h
  have hz : q (scalarPoint σ₂ (scale σ₂ g)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (scalarCentral σ₂ (scale σ₂ g)).property
  have hq : q g₁ = q g := by
    calc
      q g₁ = q (scalarPoint σ₂ (scale σ₂ g)) * q g₁ := by rw [hz, one_mul]
      _ = q g := by rw [← map_mul, scalarPoint_mul_normalized]
  change cc g ∈ {cc 1, cc s}
  have hccg : cc g₁ = cc g := congrArg ConnectedComponents.mk hq
  rw [← hccg]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact Or.inl (hcc g₁ 1 (by rw [map_one]; exact Units.ext h))
  · exact Or.inr (mem_singleton_iff.mpr (hcc g₁ s (by rw [swapPoint_multiplier]; exact Units.ext h)))

end RankTwo

/-- The finite vectors of a Harris packet member form an internal direct sum of
irreducible modules indexed by the component count of the actual adjoint quotient. -/
theorem harrisPacketDecomposition
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (ρ : (AlgebraInvolution.baseChange σ L).AlgebraicRepresentation W) :
    HarrisPacketDecompositionStatement.{u,v,w,a,h} D C ρ := by
  intro hρ χ _ μ hμ P hP
  obtain ⟨hdisc, hχ, hinf⟩ := hP
  by_cases hr : 3 ≤ n ∨ ∃ τ : E →+* ℝ, τ ≠ C.distinguished
  · exact decompose_positive_case P hχ hdisc.1 hr
  · have hn : n = 2 := by
      have hgt := D.rank_gt_one
      have hlt : ¬ 3 ≤ n := fun h => hr (Or.inl h)
      omega
    have hone : ∀ τ : E →+* ℝ, τ = C.distinguished :=
      fun τ => not_not.mp (fun h => hr (Or.inr ⟨τ, h⟩))
    subst n
    rw [rankTwo_component_count hone]
    obtain ⟨S, hK, hL, hsum, hirr, _⟩ := harrisRankTwoSwappedSummands P hone hχ ρ hρ hinf hμ hdisc
    exact ⟨S, hK, hL, hsum, hirr⟩

end Langlands.Shimura.KottwitzReal
