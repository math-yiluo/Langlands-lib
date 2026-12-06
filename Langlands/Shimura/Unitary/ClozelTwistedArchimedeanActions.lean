import Langlands.Shimura.Unitary.ClozelMultiplierTwistedPair
import Langlands.Shimura.Unitary.SimilitudeAutomorphicUnitaryFactors

/-! # The real scalar and unitary actions of the multiplier twist -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution KottwitzReal Langlands.Archimedean

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "P" => D.archimedeanPair C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "φ" => D.complexLieChartEquiv C
local notation "ι" => D.unitaryArchimedeanPairInclusion C
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "χK" => D.clozelCompactMultiplierCharacter C
local notation "dχ" => D.clozelMultiplierLieCharacter C

set_option maxHeartbeats 850000 in
theorem clozelCompactMultiplierCharacter_val (e : ℕ) (k : D.archimedeanCentralizer C) :
    (χK e k : ℂ) =
      (Real.sqrt |((harrisArchimedeanInvolution n I d₀).multiplier (κ k).val : ℝ)| : ℂ) ^ e := by
  change (D.clozelMultiplierNormOnPoints e (k.val, 1) : ℂ) = _
  rw [D.clozelMultiplierNormOnPoints_real, ← C.realSimilitudesEquiv_multiplier D.totallyRealBasis k.val]
  rfl

set_option maxHeartbeats 850000 in
/-- On the positive split scalars the compact character is the real `e`-th power. -/
theorem clozelCompactMultiplierCharacter_scalar (e : ℕ) (a : positiveRealScalars) :
    (χK e (z a) : ℂ) = ((a.val : ℝ) : ℂ) ^ e := by
  change (D.clozelMultiplierNormOnPoints e ((z a).val, 1) : ℂ) = _
  rw [D.clozelMultiplierNormOnPoints_real]
  change (Real.sqrt |(a.val : ℝ) ^ 2| : ℂ) ^ e = _
  rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos a.property]

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
/-- The multiplier differential on the positive scalar generator is `e`. -/
theorem clozelMultiplierLieCharacter_scalar (e : ℕ) : dχ e Z = e := by
  rw [D.clozelMultiplierLieCharacter_tmul C, D.lieMultiplier_positiveRealScalarLieGenerator,
    one_mul]
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem clozelCompactMultiplierCharacter_unitary (e : ℕ) (k : harrisUnitaryK n I d₀) :
    χK e ((ι).groupHom k) = 1 := by
  apply Units.ext
  rw [D.clozelCompactMultiplierCharacter_val C]
  have hk : κ ((ι).groupHom k) = harrisUnitaryKInclusion n I d₀ k := by
    change κ ((κ).symm (harrisUnitaryKInclusion n I d₀ k)) = _
    rw [MulEquiv.apply_symm_apply]
  rw [hk]
  change (Real.sqrt |(1 : ℝ)| : ℂ) ^ e = 1
  simp

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
theorem clozelMultiplierLieCharacter_unitary (e : ℕ) (X : HarrisUnitaryLieAlgebra n I) :
    dχ e ((ι).lieHom X) = 0 := by
  change (e : ℂ) / 2 * (φ ((φ).symm (harrisUnitaryLieInclusion n I X))).factor = 0
  rw [LieEquiv.apply_symm_apply]
  exact mul_zero _

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (D.archimedeanCentralizer C) V)
  (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

set_option maxHeartbeats 850000 in
/-- On the unitary compact the identity intertwines the twisted and original actions. -/
def clozelMultiplierTwistUnitaryEquiv (e : ℕ) :
    Representation.Equiv ((Langlands.twist (χK e).toMonoidHom ρ).comp (ι).groupHom)
      (ρ.comp (ι).groupHom) where
  __ := LinearEquiv.refl ℂ V
  isIntertwining' k := by
    ext v
    change (χK e ((ι).groupHom k) : ℂ) • ρ ((ι).groupHom k) v = ρ ((ι).groupHom k) v
    rw [D.clozelCompactMultiplierCharacter_unitary C, Units.val_one, one_smul]

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
theorem clozelMultiplierLieTwist_unitary (e : ℕ) (X : HarrisUnitaryLieAlgebra n I) (v : V) :
    D.clozelMultiplierLieTwist C π e ((ι).lieHom X) v = π ((ι).lieHom X) v := by
  rw [D.clozelMultiplierLieTwist_apply C, D.clozelMultiplierLieCharacter_unitary C, zero_smul, add_zero]

set_option maxHeartbeats 1900000 in
/-- Twisting a unitarizable archimedean module by `|ν|^(e/2)` makes it
essentially unitarizable with real parameter `e`. -/
theorem isHarrisEssentiallyUnitarizable_clozelMultiplierTwist (e : ℕ)
    (h : (P).IsUnitarizable ρ π) :
    IsHarrisEssentiallyUnitarizable
      ((Langlands.twist (χK e).toMonoidHom ρ).comp (κ).symm.toMonoidHom)
      ((D.clozelMultiplierLieTwist C π e).comp (φ).symm.toLieHom) := by
  obtain ⟨b, hb⟩ := h
  let : InnerProductSpace.Core ℂ V := b.toInnerProductCore
  have hright (v w : V) (c : ℂ) : b.inner v (c • w) = c * b.inner v w :=
    InnerProductSpace.Core.inner_smul_right (𝕜 := ℂ) v w
  have hadd (u v w : V) : b.inner u (v + w) = b.inner u v + b.inner u w :=
    InnerProductSpace.Core.inner_add_right (𝕜 := ℂ) u v w
  refine ⟨e, b.toInnerProductCore, ?_, ?_⟩
  · intro k v w
    let m : ℝ := |((harrisArchimedeanInvolution n I d₀).multiplier k : ℝ)|
    let c : ℂ := (Real.sqrt m : ℂ) ^ e
    let k' := (κ).symm k
    have hc : (χK e k' : ℂ) = c := by
      rw [D.clozelCompactMultiplierCharacter_val C, (κ).apply_symm_apply]
    have hcc : conj c * c = ((m ^ (e : ℝ) : ℝ) : ℂ) := by
      change conj ((Real.sqrt m : ℂ) ^ e) * (Real.sqrt m : ℂ) ^ e = _
      rw [map_pow, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul,
        ← pow_two, Real.sq_sqrt (abs_nonneg _), Real.rpow_natCast, Complex.ofReal_pow]
    change b.inner ((χK e k' : ℂ) • ρ k' v) ((χK e k' : ℂ) • ρ k' w) =
      ((m ^ (e : ℝ) : ℝ) : ℂ) * b.inner v w
    rw [hc, b.smul_left, hright, b.invariant, ← mul_assoc, hcc]
  · intro X hX v w
    let Y := (φ).symm X
    have hY : Y ∈ (P).realForm := by
      rw [← D.complexLieChartEquiv_image_realForm C] at hX
      obtain ⟨x, hx, he⟩ := hX
      rw [show Y = x from (φ).symm_apply_eq.mpr he.symm]
      exact hx
    have hreal : (X.factor.re : ℂ) = X.factor := by
      apply Complex.ext
      · simp
      · exact hX.1.symm
    let a : ℝ := (e : ℝ) * X.factor.re / 2
    have ha : dχ e Y = (a : ℂ) := by
      change (e : ℂ) / 2 * (φ ((φ).symm X)).factor = (a : ℂ)
      rw [LieEquiv.apply_symm_apply, ← hreal]
      dsimp only [a]
      push_cast
      ring
    change b.inner (D.clozelMultiplierLieTwist C π e Y v) w +
      b.inner v (D.clozelMultiplierLieTwist C π e Y w) =
      (((e : ℝ) * X.factor.re : ℝ) : ℂ) * b.inner v w
    rw [D.clozelMultiplierLieTwist_apply C, D.clozelMultiplierLieTwist_apply C, ha,
      b.add_left, b.smul_left, hadd, hright, Complex.conj_ofReal]
    calc
      _ = (b.inner (π Y v) w + b.inner v (π Y w)) + 2 * (a : ℂ) * b.inner v w := by ring
      _ = _ := by
        rw [hb Y hY v w, zero_add]
        dsimp only [a]
        push_cast
        ring

end Langlands.Shimura.CentralSimpleUnitaryData
