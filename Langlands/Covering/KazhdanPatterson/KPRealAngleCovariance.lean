import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Covering.KazhdanPatterson.KPEisensteinRootTwist
import Langlands.Covering.KazhdanPatterson.KPRealCorootWeights
import Langlands.Covering.KazhdanPatterson.KPRealRootPowerParity
import Langlands.Global.Factors.HeckeArchimedeanComponents

/-! # Covariance in the real angle chart of the adelic cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.PrimitiveAdelicHeight Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean RealBlockRotation
open scoped Classical NNReal commutatorElement

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {v : NumberField.InfinitePlace K}
  (hv : v.IsReal) (χ : HeckeCharacter K)

local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)

private def expUnit (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_pos t).ne'

private theorem full_realPlaceIdele (a : ℝˣ) :
    ((IdeleAbsoluteValue.full K ((Pᵥ).unitIdele.toMonoidHom a) : ℝ≥0) : ℝ) = |(a : ℝ)| := by
  change ((IdeleAbsoluteValue.full K (infiniteIdeleInclusion K v
    (Units.map (Pᵥ).ringEquiv.symm.toMonoidHom a)) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hv.mult_eq_one, pow_one]
  change ‖(Pᵥ).ringEquiv.symm (a : ℝ)‖ = _
  rw [← (Pᵥ).norm_ringEquiv, RingEquiv.apply_symm_apply, Real.norm_eq_abs]

private theorem full_realPlaceIdele_exp (t : ℝ) :
    ((IdeleAbsoluteValue.full K ((Pᵥ).unitIdele.toMonoidHom (expUnit t)) : ℝ≥0) : ℝ) = Real.exp t :=
  (full_realPlaceIdele hv _).trans (abs_of_pos (Real.exp_pos t))

private theorem realCharacter_exp (t : ℝ) :
    (χ.onIdeles ((Pᵥ).unitIdele.toMonoidHom (expUnit t)) : ℂ) = Complex.exp ((dᵥ).exponent * (t : ℂ)) := by
  change ((dᵥ).character (expUnit t) : ℂ) = _
  rw [(dᵥ).character_eq]
  simp only [expUnit, Units.val_mk0, abs_of_pos (Real.exp_pos t),
    div_self (Real.exp_pos t).ne', Complex.ofReal_one, one_pow, one_mul]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]

private theorem realCharacter_sign :
    (χ.onIdeles ((Pᵥ).unitIdele.toMonoidHom (-1)) : ℂ) = (-1 : ℂ) ^ (dᵥ).parity.val := by
  change ((dᵥ).character (-1) : ℂ) = _
  rw [(dᵥ).character_eq]
  simp

/-- The projected half-turn is the adjacent real coroot at `-1`. -/
theorem inclusion_realAngleHalfTurn {i j : Fin r} (hij : j.val = i.val + 1) :
    (Pᵥ).inclusion r (blockRotation r i Real.pi) = kpCorootMatrix i j ((Pᵥ).unitIdele.toMonoidHom (-1)) := by
  have hp : (i : ℕ) + 1 < r := hij ▸ j.isLt
  have hi : RealBlockRotation.ia hp = i := Fin.ext rfl
  have hj : RealBlockRotation.ib hp = j := Fin.ext hij.symm
  have hne : i ≠ j := by omega
  have hrot :
      blockRotation r i Real.pi = Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) (-1)) := by
    rw [blockRotation_pi hp, hi, hj]
    apply Units.ext
    rw [Units.val_mul, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
      signReflection_val, signReflection_val, Matrix.diagonal_mul_diagonal,
      Iwasawa.diagonalUnits_val]
    congr 1
    funext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [adjacentDiagonal, hki, hkj, hne, hne.symm]
  rw [hrot, (Pᵥ).inclusion_diagonalUnits, kpCorootMatrix, MonoidHom.comp_apply, ← kpCorootTuple_map]
  congr 1
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [adjacentDiagonal, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne, hki, hkj, hne, hne.symm]

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)

private theorem projection_rootPowerElement (hA : ∀ a : A, a ^ n = 1)
    (i j : Fin r) (x : Ideles K) :
    p (kpRootPowerElement D c hA i j x) = kpCorootMatrix i j (x ^ n) := by
  change p (kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x)) = _
  rw [kpNumberFieldAdelicProjection_kpRootPowerLift D hA]
  have hcomm : ⁅kpCorootMatrix i j x, kpSignMatrix K i⁆ = 1 :=
    diagonalMatrixUnits_commutatorElement _ _ _
  rw [hcomm, one_pow, mul_one, map_pow]

private theorem height_rootPowerElement (hA : ∀ a : A, a ^ n = 1) {i j : Fin r} (hij : i ≠ j)
    (x : Ideles K) (ν : Fin r → ℂ) :
    borelHeightCharacter ν (kpPowerCenterCoordinates D c (kpRootPowerElement D c hA i j x)) =
      (HeckeCharacter.normPower K (n * (ν i - ν j)) (ideleClassMap K x) : ℂ) := by
  let m := kpRootPowerElement D c hA i j x
  let m' := kpAdelicPowerCoroot D c hij x
  have hp' : p m' = kpCorootMatrix i j (x ^ n) := by
    change p (kpAdelicCorootLift D hij (x ^ n)) = _
    rw [kpAdelicCorootLift_projects, kpCorootMatrix, MonoidHom.comp_apply]
    congr 1
    funext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne,
        hki, hkj, hij, hij.symm]
  have hp : diag (kpPowerCenterCoordinates D c m) = diag (kpPowerCenterCoordinates D c m') := by
    rw [kpPowerCenterCoordinates_spec, kpPowerCenterCoordinates_spec,
      projection_rootPowerElement D c hA, hp']
  have hcoords : kpPowerCenterCoordinates D c m = kpPowerCenterCoordinates D c m' := by
    funext k
    apply Units.ext
    simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
      using congrArg (fun g : AdelicGL K r => g.val k k) hp
  change borelHeightCharacter ν (kpPowerCenterCoordinates D c m) = _
  rw [hcoords]
  have htwist := congrArg (fun z : ℂˣ => (z : ℂ))
    (kpEisensteinTwist_powerCoroot D c ν (1 : M →* ℂˣ) hij x)
  simpa only [kpEisensteinTwist_apply, MonoidHom.one_apply, Units.val_one, Units.val_mul, one_mul]
    using htwist

private theorem rootPowerElement_action [TopologicalSpace E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ) {i j : Fin r} {ω : M →* ℂˣ}
    (hA : ∀ a : A, a ^ n = 1)
    (hij : i ≠ j) (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ)
    (ν : Fin r → ℂ) {f : E → ℂ}
    (hf : IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) f) (x : Ideles K) (g : E) :
    f ((kpRootPowerElement D c hA i j x : E) * g) =
      (χ.onIdeles x : ℂ) *
        Complex.exp ((n : ℂ) * (ν i - ν j) *
          (Real.log ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) *
        ((((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^
          ((n : ℝ) * (borelRho r i - borelRho r j)) : ℝ) : ℂ) * f g := by
  let m := kpRootPowerElement D c hA i j x
  have hp : p m = diag ((Pi.mulSingle i x * Pi.mulSingle j x⁻¹ : Fin r → Ideles K) ^ n) := by
    rw [projection_rootPowerElement D c hA, kpCorootMatrix, MonoidHom.comp_apply, map_pow,
      kpCorootTuple_apply]
  rw [hf.1 m g, kpEisensteinTwist_apply, height_rootPowerElement D c hA hij,
    ← hχ.onIdeles_eq D c hA, HeckeCharacter.normPower_apply, IdeleAbsoluteValue.ideleClass_class,
    borelHalfModulus_of_map_eq_diagonal _ hp, prod_full_rpow_rootPower (borelRho r) hij]

private theorem realCharacter_sign_degreeTwo (hn : n = 2) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} {ω : M →* ℂˣ} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) :
    χ.onIdeles (infiniteIdeleInclusion K v (-1)) = 1 := by
  subst n
  exact kpRealRootPowerParity D c hA hχ v

/-- A degree-two root power Hecke character has even real Tate parity. -/
theorem kpRealRootParity_eq_zero_of_degree_two (hn : n = 2) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} {ω : M →* ℂˣ} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) :
    (dᵥ).parity = 0 := by
  have hneg : (Pᵥ).unitIdele.toMonoidHom (-1) = infiniteIdeleInclusion K v (-1) :=
    congrArg (infiniteIdeleInclusion K v)
      (Units.map_neg_one (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm)
  have hs := congrArg (fun z : ℂˣ => (z : ℂ))
    (realCharacter_sign_degreeTwo χ D c hn hA hχ (v := v))
  rw [← hneg, realCharacter_sign hv χ] at hs
  by_contra hparity
  have hval : (dᵥ).parity.val = 1 := by
    have hlt := (dᵥ).parity.isLt
    have hnonzero : (dᵥ).parity.val ≠ 0 := fun h => hparity (Fin.ext h)
    omega
  rw [hval] at hs
  norm_num at hs

/-- The real part of the exponent of the local root power character is the real root gap
multiplied by the degree of the cover. -/
theorem kpRealRootExponent_re {i j : Fin r} {ω : M →* ℂˣ}
    {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c ω l)
    (hij : i ≠ j) (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) :
    (dᵥ).exponent.re = (n : ℝ) * (l i - l j) := by
  have h := hχ.norm_onIdeles hl hij ((Pᵥ).unitIdele.toMonoidHom (expUnit 1))
  rw [realCharacter_exp hv χ, Complex.norm_exp, full_realPlaceIdele_exp hv, ← Real.exp_mul] at h
  simp only [Complex.ofReal_one, mul_one, one_mul] at h
  exact Real.exp_injective h

/-- At degree one the lifted negative unit coroot acts by the real Tate sign. -/
theorem kpRealLinearCorootCovariance [TopologicalSpace E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ) {i j : Fin r} {ω : M →* ℂˣ}
    (hn : n = 1) (hA : ∀ a : A, a ^ n = 1)
    (hij : i ≠ j) (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ)
    (d₀ : E) (hd₀ : p d₀ = kpCorootMatrix i j ((Pᵥ).unitIdele.toMonoidHom (-1)))
    (ν : Fin r → ℂ) {f : E → ℂ}
    (hf : IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) f) (g : E) :
    f (d₀ * g) = (-1 : ℂ) ^ (dᵥ).parity.val * f g := by
  have hnorm : ((IdeleAbsoluteValue.full K ((Pᵥ).unitIdele.toMonoidHom (-1)) : ℝ≥0) : ℝ) = 1 := by
    rw [full_realPlaceIdele hv]
    simp
  let x : Ideles K := (Pᵥ).unitIdele.toMonoidHom (-1)
  obtain ⟨b, hb⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have helem : (kpRootPowerElement D c hA i j x : E) = d₀ := by
    change kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x) = _
    change p d₀ = kpCorootMatrix i j x at hd₀
    rw [← hb, ← hd₀, kpRootPowerLift_eq D hA]
    simp [hn]
  rw [← helem, rootPowerElement_action χ D c U hA hij hχ ν hf,
    show x = (Pᵥ).unitIdele.toMonoidHom (-1) from rfl, realCharacter_sign hv χ, hnorm]
  simp

/-- A positive real coroot acts by the local root exponent, height twist and full
coroot contribution to the Borel half modulus. A lift of the negative unit coroot
acts by negation when the root power character is odd. -/
def KPRealCorootCovarianceStatement (hv : v.IsReal) (χ : HeckeCharacter K)
    {i j : Fin r} {ω : M →* ℂˣ} [TopologicalSpace E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ) : Prop :=
  (primitiveRoots n K).Nonempty → (∀ a : A, a ^ n = 1) →
  i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j χ →
  let P := ArchimedeanPlaceModel.ofIsReal hv
  let d := realCompletionCharacterData hv (χ.infiniteComponent v)
  (∀ (a : ℝ → E), a 0 = 1 → (∀ s t, a (s + t) = a s * a t) →
    (∀ t, p (a t) = P.inclusion r (realAnglePositiveCoroot i j t)) →
    ∀ (ν : Fin r → ℂ) (f : E → ℂ),
      IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) f →
      ∀ (t : ℝ) (g : E), f (a t * g) =
        Complex.exp ((d.exponent / (n : ℂ) + (ν i - ν j) +
          ((borelRho r i - borelRho r j : ℝ) : ℂ)) * (t : ℂ)) * f g) ∧
  (∀ d₀ : E, p d₀ = kpCorootMatrix i j (P.unitIdele.toMonoidHom (-1)) →
    ∀ (ν : Fin r → ℂ) (f : E → ℂ),
      IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) f →
      d.parity ≠ 0 → ∀ g : E, f g + f (d₀ * g) = 0)

theorem kpRealCorootCovariance [TopologicalSpace E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ) {i j : Fin r} {ω : M →* ℂˣ} :
    KPRealCorootCovarianceStatement D c hv χ U (i := i) (j := j) (ω := ω) := by
  intro hζ hA hij hχ
  constructor
  · intro a ha₀ hadd hproj ν f hf t g
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hscale : (n : ℝ) * (t / n) = t := mul_div_cancel₀ _ hn
    have helem : (kpRootPowerElement D c hA i j ((Pᵥ).unitIdele.toMonoidHom (expUnit (t / n))) : E) =
        a t :=
      (kpRealPositiveCorootPower D c hA Pᵥ hij a ha₀ hadd hproj (t / n)).trans
        (congrArg a hscale)
    let ρ := borelRho r i - borelRho r j
    have hmod : ((Real.exp (t / n) ^ ((n : ℝ) * ρ) : ℝ) : ℂ) =
        Complex.exp ((ρ : ℂ) * (t : ℂ)) := by
      rw [← Real.exp_mul, ← mul_assoc, mul_comm (t / n), hscale, Complex.ofReal_exp,
        Complex.ofReal_mul, mul_comm]
    rw [← helem, rootPowerElement_action χ D c U hA hij hχ ν hf, realCharacter_exp hv χ,
      full_realPlaceIdele_exp hv, Real.log_exp, hmod, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    dsimp only [ρ]
    push_cast
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  · intro d₀ hd₀ ν f hf hodd g
    have hparity : (dᵥ).parity.val = 1 := by
      have hlt := (dᵥ).parity.isLt
      have hnonzero : (dᵥ).parity.val ≠ 0 := fun h => hodd (Fin.ext h)
      omega
    rcases eq_one_or_eq_two_of_isReal hζ hv with hn | hn
    · rw [kpRealLinearCorootCovariance hv χ D c U hn hA hij hχ d₀ hd₀ ν hf g, hparity]
      simp
    · exact (hodd (kpRealRootParity_eq_zero_of_degree_two hv χ D c hn hA hχ)).elim

/-- In the real angle chart a positive coroot acts by its local inducing exponent,
the height twist and the simple Borel half modulus. In odd parity the two angular
endpoint values sum to zero. -/
def KPRealAngleCovarianceStatement (hv : v.IsReal) (χ : HeckeCharacter K)
    {i j : Fin r} {ω : M →* ℂˣ} [TopologicalSpace E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ) : Prop :=
  (primitiveRoots n K).Nonempty → (∀ a : A, a ^ n = 1) →
  j.val = i.val + 1 → IsKPRootPowerHeckeCharacter D c ω i j χ →
  let P := ArchimedeanPlaceModel.ofIsReal hv
  let d := realCompletionCharacterData hv (χ.infiniteComponent v)
  (∀ (a : ℝ → E), a 0 = 1 → (∀ s t, a (s + t) = a s * a t) →
    (∀ t, p (a t) = P.inclusion r (realAnglePositiveCoroot i j t)) →
    ∀ (ν : Fin r → ℂ) (f : E → ℂ),
      IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) f →
      ∀ (t : ℝ) (g : E), f (a t * g) =
        Complex.exp ((d.exponent / (n : ℂ) + (ν i - ν j) + 1) * (t : ℂ)) * f g) ∧
  (∀ (k : ℝ → E), p (k Real.pi) = P.inclusion r (blockRotation r i Real.pi) →
    ∀ (ν : Fin r → ℂ) (f : E → ℂ),
      IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) f →
      d.parity ≠ 0 → ∀ g : E, f g + f (k Real.pi * g) = 0)

theorem kpRealAngleCovariance [TopologicalSpace E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ) {i j : Fin r} {ω : M →* ℂˣ} :
    KPRealAngleCovarianceStatement D c hv χ U (i := i) (j := j) (ω := ω) := by
  intro hζ hA hij hχ
  have hne : i ≠ j := by omega
  obtain ⟨hpos, hsign⟩ := kpRealCorootCovariance hv χ D c U hζ hA hne hχ
  refine ⟨?_, fun k hk => hsign (k Real.pi) (hk.trans (inclusion_realAngleHalfTurn hv hij))⟩
  simpa only [borelRho_sub_of_succ r hij, Complex.ofReal_one] using hpos

end Langlands.KazhdanPatterson
