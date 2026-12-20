import Langlands.Covering.KazhdanPatterson.KPInfiniteBlockCoordinates

/-! # Normalized block twists at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff InnerProductSpace NNReal
open MeasureTheory NumberField Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis
open Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula.ArchimedeanUnitary
open AdelicBlockDeterminantCharacter

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "V" => EuclideanSpace ℝ (Fin B.length)
local notation "G" => InfiniteAdelicGL K n
local notation "Q" => B.parabolic (InfiniteAdeles K)
local notation "s" => kpInfiniteBlockSection K B
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight K B)

/-- The pairwise determinant character pulled back to the infinite parabolic. -/
def kpInfiniteBlockModulus : Q →ₜ* ℝ≥0ˣ :=
  (infiniteLeviCharacter K B).comp (B.leviProjectionContinuous (InfiniteAdeles K))

theorem kpInfiniteBlockModulus_ker (z : Y) : kpInfiniteBlockModulus K B z.val = 1 := by
  let m := B.leviProjection (InfiniteAdeles K) z.val
  have h : (kpInfiniteBlockHeight K B z.val).toAdd = 0 := congrArg Multiplicative.toAdd z.property
  have hd (i : Fin B.length) : infiniteDeterminantNorm K (B.size i) (m i) = 1 := by
    apply kpSplitLog.injective
    have h' : kpSplitLog (infiniteDeterminantNorm K (B.size i) (m i)) = 0 :=
      congrArg (fun x : V => x i) h
    rw [h']
    change 0 = Real.log (((1 : ℝ≥0ˣ) : ℝ≥0) : ℝ)
    simp
  change infiniteLeviCharacter K B m = 1
  rw [infiniteLeviCharacter_apply]
  simp [hd]

/-- The positive square root on the section, as a complex scalar. -/
def kpInfiniteBlockHalf (t : V) : ℂ :=
  (Real.sqrt ((kpInfiniteBlockModulus K B (s (Multiplicative.ofAdd t)) : ℝ≥0) : ℝ) : ℂ)

theorem smooth_kpInfiniteBlockHalf : ContDiff ℝ ∞ (kpInfiniteBlockHalf K B) := by
  let δ := (kpInfiniteBlockModulus K B).toMonoidHom.comp s
  let f : V →+ ℝ := {
    toFun := fun t => kpSplitLog (δ (Multiplicative.ofAdd t))
    map_zero' := by
      rw [show Multiplicative.ofAdd (0 : V) = 1 from rfl,map_one]
      change Real.log (((1 : ℝ≥0ˣ) : ℝ≥0) : ℝ) = 0
      simp
    map_add' := by intro x y; rw [ofAdd_add,map_mul,kpSplitLog_mul] }
  have hf : Continuous f := kpSplitLog.continuous.comp
    ((kpInfiniteBlockModulus K B).continuous.comp (continuous_kpInfiniteBlockSection K B))
  let l := f.toRealLinearMap hf
  have he : kpInfiniteBlockHalf K B = fun t => (Real.exp (l t / 2) : ℂ) := by
    funext t
    rw [Real.exp_half]
    let u := δ (Multiplicative.ofAdd t)
    change (Real.sqrt ((u : ℝ≥0) : ℝ) : ℂ) = (Real.sqrt (Real.exp (Real.log ((u : ℝ≥0) : ℝ))) : ℂ)
    rw [Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr u.ne_zero))]
  rw [he]
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (l.contDiff.div_const _))

/-- The product of the unitary block twists and the positive half of the
pairwise determinant character. The parameters are imaginary parts of the determinant exponents. -/
def kpInfiniteInducingScalar (a : Fin B.length → ℝ) (q : Q) : ℂ :=
  (∏ i, Complex.exp (↑(kpSplitLog (infiniteBlockDeterminantNorm K B i
    (B.leviProjection (InfiniteAdeles K) q)) * a i) * Complex.I)) *
      (Real.sqrt ((kpInfiniteBlockModulus K B q : ℝ≥0) : ℝ) : ℂ)

/-- The sign and factor of `2π` convert Fourier frequency to the imaginary
part of the determinant exponent. -/
theorem kpInfiniteInducingScalar_split (ξ t : V) (z : Y) :
    kpInfiniteInducingScalar K B (fun i => -2 * Real.pi * ξ i) (s (Multiplicative.ofAdd t) * z.val) =
      Complex.exp (↑(-2 * Real.pi * ⟪t,ξ⟫_ℝ) * Complex.I) * kpInfiniteBlockHalf K B t := by
  let q := s (Multiplicative.ofAdd t) * z.val
  have h : kpInfiniteBlockHeight K B q = Multiplicative.ofAdd t := by
    rw [show q = _ * _ from rfl,map_mul,kpInfiniteBlockHeight_section,
      show kpInfiniteBlockHeight K B z.val = 1 from z.property,mul_one]
  have hd (i : Fin B.length) : kpSplitLog (infiniteBlockDeterminantNorm K B i
      (B.leviProjection (InfiniteAdeles K) q)) = t i :=
    congrArg (fun x : Multiplicative V => x.toAdd i) h
  unfold kpInfiniteInducingScalar kpInfiniteBlockHalf
  rw [map_mul (kpInfiniteBlockModulus K B), kpInfiniteBlockModulus_ker, mul_one]
  congr 1
  rw [← Complex.exp_sum,PiLp.inner_apply,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring

variable [MeasurableSpace (InfiniteAdelicGL K n)]
  {F H D : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group D]
  (ν : Measure (standardInfiniteCompact K n)) (ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F)
  (π : (Fin B.length → ℝ) → InfiniteAdelicGL K n →* H →L[ℂ] H)
  (τ : (Fin B.length → ℝ) → D →* H →L[ℂ] H) (U : Subgroup D) (J : H →L[ℂ] Lp F 2 ν)

/-- A compact model for the normalized induced representations with the
untwisted action trivial on the positive scalar section. -/
def HasKPNormalizedBlockOrbits : Prop :=
  (∀ t, ρ (s t) = 1) ∧ ∀ a, ∃ S : Set H, Dense (Submodule.span ℂ S : Set H) ∧ ∀ w ∈ S,
    ∃ f : C(G,F), (∀ᵐ k ∂ν, J w k = f k.val) ∧
      (∀ g : G, ∀ᵐ k ∂ν, J (π a g (fixedProjection ((τ a).comp U.subtype) w)) k = f (k.val * g)) ∧
      ∀ (q : Q) (g : G), f (q.val * g) = kpInfiniteInducingScalar K B a q • ρ q (f g)

/-- Conversion from the usual pointwise covariance to the Fourier model. -/
theorem HasKPNormalizedBlockOrbits.fourier (h : HasKPNormalizedBlockOrbits K B ν ρ π τ U J) :
    HasKPInfiniteBlockOrbits K B ν (kpInfiniteBlockHalf K B) (fun z => ρ z.val)
      (fun ξ => π (fun i => -2 * Real.pi * ξ i)) (fun ξ => τ (fun i => -2 * Real.pi * ξ i)) U J := by
  intro ξ
  obtain ⟨S,hS,hf⟩ := h.2 (fun i => -2 * Real.pi * ξ i)
  refine ⟨S,hS,fun w hw => ?_⟩
  obtain ⟨f,h₀,hg,ht⟩ := hf w hw
  refine ⟨f,h₀,hg,fun k z t => ?_⟩
  change f ((s (Multiplicative.ofAdd t) * z.val : Q).val * k.val) = _
  rw [ht,kpInfiniteInducingScalar_split,map_mul ρ,h.1,one_mul]
  rfl

end Langlands.KazhdanPatterson
