import Langlands.Global.SimilitudeCentralLieSplitting
import Langlands.Global.SimilitudeLocalNormExponential
import Langlands.Shimura.Unitary.SimilitudeLocalExponential
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # The special unitary directions of the local similitude exponential chart -/

noncomputable section

set_option autoImplicit false

open Filter Module _root_.Topology
open scoped TensorProduct Topology

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped Langlands.Shimura.AlgebraInvolution

section Multiplier

attribute [local instance] LieRing.ofAssociativeRing

variable {L C : Type*} [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L]
  [CompleteSpace L] [NormedRing C] [NormedAlgebra L C] [FiniteDimensional L C] [Nontrivial C]
  (τ : AlgebraInvolution L C)

omit [IsUltrametricDist L] [Nontrivial C] in
private theorem apply_exp (x : C) : τ (NormedSpace.exp x) = NormedSpace.exp (τ x) := by
  let e : C ≃ₗ[L] C := LinearEquiv.ofInvolutive τ.linear τ.involutive
  have hpow (n : ℕ) : τ (x ^ n) = τ x ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, τ.apply_mul, ih, pow_succ']
  simp only [NormedSpace.exp_eq_tsum L]
  change e.toContinuousLinearEquiv (∑' n : ℕ, ((n.factorial : L)⁻¹) • x ^ n) = _
  rw [e.toContinuousLinearEquiv.map_tsum]
  exact tsum_congr fun n => by change τ (_ • _) = _; rw [τ.apply_smul, hpow]

/-- In the local exponential chart the multiplier is one exactly on the skew directions. -/
theorem eventually_multiplier_exp_eq_one_iff :
    ∀ᶠ (x : τ.similitudeLieAlgebra) in 𝓝 0, ∀ g : τ.similitudes,
      (τ.underlyingUnit g : C) = NormedSpace.exp (x : C) →
        (τ.multiplier g = 1 ↔ (x : C) + τ x = 0) := by
  let : CompleteSpace C := FiniteDimensional.complete L C
  have hchart : ExponentialChartStatement (F := L) (A := C) := exponentialChart
  obtain ⟨e, he0, _, _, hconv, he⟩ := hchart Set.univ isOpen_univ (Set.mem_univ _)
  let i : τ.similitudeLieAlgebra → C := fun x => x
  have hi : Continuous i := continuous_subtype_val
  have hτ : Continuous (τ : C → C) := τ.linear.continuous_of_finiteDimensional
  have hsum : Continuous (fun x => i x + τ (i x)) := hi.add (hτ.comp hi)
  have hU : e.source ∈ 𝓝 (0 : C) := e.open_source.mem_nhds he0
  have h₁ : ∀ᶠ x in 𝓝 (0 : τ.similitudeLieAlgebra), i x ∈ e.source :=
    hi.continuousAt hU
  have h₂ : ∀ᶠ x in 𝓝 (0 : τ.similitudeLieAlgebra), τ (i x) ∈ e.source := by
    apply (hτ.comp hi).continuousAt
    simpa only [Function.comp_apply, i, Submodule.coe_zero, τ.apply_zero] using hU
  have h₃ : ∀ᶠ x in 𝓝 (0 : τ.similitudeLieAlgebra), i x + τ (i x) ∈ e.source := by
    apply hsum.continuousAt
    simpa only [i, Submodule.coe_zero, τ.apply_zero, add_zero] using hU
  refine (h₁.and (h₂.and h₃)).mono ?_
  rintro x ⟨hx, hτx, hsumx⟩ g hg
  obtain ⟨c, hc⟩ := (τ.mem_similitudeLieAlgebra_iff (i x)).mp x.property
  have hc' : Commute (i x) (τ (i x)) := by
    rw [τ.apply_eq_sub_of_add_eq hc]
    have hcentral : Commute (i x) (algebraMap L C c) :=
      (Algebra.commutes c (i x)).symm
    exact hcentral.sub_right (Commute.refl _)
  have hm := (τ.mem_similitudes_iff g.val).mp g.property
  change (τ.underlyingUnit g : C) * τ (τ.underlyingUnit g) =
    algebraMap L C (τ.multiplier g : L) at hm
  rw [hg, τ.apply_exp, ← NormedSpace.exp_add_of_commute_of_mem_ball hc'
    (hconv hx) (hconv hτx)] at hm
  have hscalar : τ.multiplier g = 1 ↔
      algebraMap L C (τ.multiplier g : L) = 1 := by
    rw [← (algebraMap L C).map_one, (algebraMap L C).injective.eq_iff, Units.ext_iff]
    rfl
  rw [hscalar, ← hm]
  change NormedSpace.exp (i x + τ (i x)) = 1 ↔ i x + τ (i x) = 0
  constructor
  · intro hn
    apply e.injOn hsumx he0
    rw [he, he, hn, NormedSpace.exp_zero]
  · rintro hn
    rw [hn, NormedSpace.exp_zero]

end Multiplier

section ScalarExtension

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalFixedCenterAlgebra rationalFixedCenterRatTower
  rationalFixedCenterTower

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B) (R : Type) [CommRing R] [Algebra ℚ R]

local notation "E₀" => RationalCenter B
local notation "F₀" => σ.rationalFixedCenter

/-- The scalar extension of the rational center as the coefficient algebra of
the restricted norm. -/
def restrictedTraceCenterTensorEquiv :=
  (Algebra.TensorProduct.comm ℚ R E₀).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange ℚ F₀ E₀ E₀ R).symm.toRingEquiv

/-- The extended special unitary Lie space is the common kernel of the skew
equation and the extended reduced trace. -/
theorem mem_baseChange_rationalSpecialUnitaryLie_iff
    (ρ : AlgebraInvolution ℚ B) (x : R ⊗[ℚ] B) :
    x ∈ ρ.rationalSpecialUnitaryLie.baseChange R ↔
      x + ρ.baseChange R x = 0 ∧ restrictedReducedTrace ℚ F₀ E₀ B R x = 0 := by
  let t := (reducedTraceLinear E₀ B).restrictScalars ℚ
  let f : B →ₗ[ℚ] B × E₀ := (LinearMap.id + ρ.linear).prod t
  have hf : ρ.rationalSpecialUnitaryLie = f.ker := by
    ext y
    rw [ρ.mem_rationalSpecialUnitaryLie_iff, LinearMap.mem_ker]
    change (ρ y = -y ∧ reducedTraceLinear E₀ B y = 0) ↔
      (y + ρ y, reducedTraceLinear E₀ B y) = (0, 0)
    rw [Prod.mk.injEq, add_comm y, eq_neg_iff_add_eq_zero]
  let e := TensorProduct.prodRight ℚ R R B E₀
  let j := σ.restrictedTraceCenterTensorEquiv R
  have h (y : R ⊗[ℚ] B) :
      ((e (f.baseChange R y)).1, j (e (f.baseChange R y)).2) =
        (y + ρ.baseChange R y, restrictedReducedTrace ℚ F₀ E₀ B R y) := by
    induction y using TensorProduct.inductionOn with
    | tmul r y =>
      rw [LinearMap.baseChange_tmul, AlgebraInvolution.baseChange_tmul,
        restrictedReducedTrace_tmul, ← TensorProduct.tmul_add]
      rfl
    | add x y hx hy =>
      have hx₁ := congrArg Prod.fst hx
      have hx₂ := congrArg Prod.snd hx
      have hy₁ := congrArg Prod.fst hy
      have hy₂ := congrArg Prod.snd hy
      dsimp only at hx₁ hx₂ hy₁ hy₂
      rw [map_add, map_add, Prod.fst_add, Prod.snd_add, j.map_add, hx₁, hx₂, hy₁, hy₂,
        (ρ.baseChange R).apply_add, map_add]
      congr 1
      abel
  have hker : f.ker.baseChange R = (f.baseChange R).ker :=
    (Module.Flat.ker_lTensor_eq R R f).symm
  rw [hf, hker, LinearMap.mem_ker]
  rw [← e.injective.eq_iff, map_zero]
  suffices hh : e (f.baseChange R x) = 0 ↔ ((e (f.baseChange R x)).1, j (e (f.baseChange R x)).2) =
      (0, 0) by rw [hh, h, Prod.mk.injEq]
  rw [Prod.ext_iff, Prod.mk.injEq, Prod.fst_zero, Prod.snd_zero, ← j.map_zero, j.injective.eq_iff]

end ScalarExtension

section LocalKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] LieRing.ofAssociativeRing rationalFixedCenterAlgebra
  rationalFixedCenterRatTower rationalFixedCenterTower

open Langlands.GroupScheme.SU3Root

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B) (R : Type) [NontriviallyNormedField R] [CharZero R]
  [CompleteSpace R] [IsUltrametricDist R] [Algebra ℚ R]

local notation "A" => R ⊗[ℚ] B
local notation "E₀" => RationalCenter B
local notation "F₀" => σ.rationalFixedCenter

variable [TopologicalSpace (R ⊗[ℚ] B)] [IsModuleTopology R (R ⊗[ℚ] B)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R (R ⊗[ℚ] B))
  {p : ℕ} (hp : p ≠ 0) (hpn : ‖(p : R)‖ < 1)

include hp hpn

private theorem eventually_restrictedNormMultiplierMap_exp_mem_ker_iff
    [Algebra.IsQuadraticExtension F₀ E₀]
    (ρ : AlgebraInvolution ℚ B) (τ : AlgebraInvolution F₀ B)
    (h : ∀ a : B, ρ a = τ a)
    (hτ : ∀ a : E₀, τ (algebraMap E₀ B a) = algebraMap E₀ B (conjugation F₀ E₀ a)) :
    letI := leftRegularNormedRing b
    ∀ᶠ (x : (ρ.baseChange R).similitudeLieAlgebra) in 𝓝 0,
      ∀ g : (ρ.baseChange R).similitudes,
        (g.1.1 : A) = NormedSpace.exp (x : A) →
          (g ∈ (restrictedNormMultiplierMap R ρ τ h hτ).ker ↔
            (x : A) ∈ ρ.rationalSpecialUnitaryLie.baseChange R) := by
  let : NormedRing A := leftRegularNormedRing b
  let : NormedAlgebra R A := leftRegularNormedAlgebra b
  have hn := eventually_restrictedNormMultiplierMap_norm_exp_eq_one_iff
    (k := ℚ) (F := F₀) (E := E₀) (B := B) (R := R) b hp hpn ρ τ h hτ
  have hi : Tendsto (fun x : (ρ.baseChange R).similitudeLieAlgebra => (x : A)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.continuousAt
  have hm := (ρ.baseChange R).eventually_multiplier_exp_eq_one_iff
  refine ((hi.eventually hn).and hm).mono ?_
  rintro x ⟨hnx, hmx⟩ g hg
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  change ((restrictedNormMultiplierMap R ρ τ h hτ g).1.1, (ρ.baseChange R).multiplier g) =
    (1, 1) ↔ _
  rw [Prod.mk.injEq, ← Units.val_inj, Units.val_one, hnx g hg, hmx g hg,
    σ.mem_baseChange_rationalSpecialUnitaryLie_iff, and_comm]

/-- In the local similitude exponential chart, the norm-multiplier kernel
corresponds to the extended special unitary Lie space. -/
theorem eventually_rationalNormMultiplierMap_exp_mem_ker_iff (hσ : σ.IsSecondKind) :
    letI := leftRegularNormedRing b
    ∀ᶠ (x : (σ.baseChange R).similitudeLieAlgebra) in 𝓝 0,
      ∀ g : (σ.baseChange R).similitudes,
        (g.1.1 : A) = NormedSpace.exp (x : A) →
          (g ∈ (σ.rationalNormMultiplierMap hσ R).ker ↔
            (x : A) ∈ σ.rationalSpecialUnitaryLie.baseChange R) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact σ.eventually_restrictedNormMultiplierMap_exp_mem_ker_iff R b hp hpn
    σ σ.overRationalFixedCenter (fun _ => rfl) (σ.apply_center_eq_conjugation hσ)

/-- The local kernel criterion for a hermitian twist, with the original
fixed field in the norm-multiplier map. -/
theorem eventually_rationalTwistNormMultiplierMap_exp_mem_ker_iff (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a) :
    letI := leftRegularNormedRing b
    ∀ᶠ (x : ((σ.hermitianTwist a ha).baseChange R).similitudeLieAlgebra) in 𝓝 0,
      ∀ g : ((σ.hermitianTwist a ha).baseChange R).similitudes,
        (g.1.1 : A) = NormedSpace.exp (x : A) →
          (g ∈ (σ.rationalTwistNormMultiplierMap hσ R a ha).ker ↔
            (x : A) ∈ (σ.hermitianTwist a ha).rationalSpecialUnitaryLie.baseChange R) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact σ.eventually_restrictedNormMultiplierMap_exp_mem_ker_iff R b hp hpn
    (σ.hermitianTwist a ha) (σ.overRationalFixedCenter.adjoint a ha) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ))

end LocalKernel

end Langlands.Shimura.AlgebraInvolution
