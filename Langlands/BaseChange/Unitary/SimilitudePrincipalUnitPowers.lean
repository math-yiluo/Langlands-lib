import Langlands.Global.Factors.HeckeFiniteRamification
import Langlands.Global.IntegralFiniteAdeles
import Langlands.Global.PositiveRealTorusLog
import Langlands.Global.RealSplitTorusIdentityComponent
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Powers of principal units in open idele subgroups

Every open subgroup of the idele group of a totally real field contains
the principal ideles of all integer units raised to a common positive
exponent. The exponent can be chosen to give total positivity as well.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open NumberField Langlands.Global Langlands.Global.PositiveRealTorus
open Langlands.Global.HeckeFunctionalEquation (integralUnitIdeles)
open scoped NumberField NNReal

variable (E : Type) [Field E] [NumberField E]

/-- View an integer unit as a unit in the number field. -/
def integerUnitToField : (𝓞 E)ˣ →* Eˣ :=
  Units.map (algebraMap (𝓞 E) E).toMonoidHom

/-- The principal idele of an integer unit. -/
def principalIntegerUnit : (𝓞 E)ˣ →* Ideles E :=
  (diagonalUnits E).comp (integerUnitToField E)

variable [IsTotallyReal E]

/-- The integer units positive at every real embedding. -/
def totallyPositiveIntegerUnits : Subgroup (𝓞 E)ˣ :=
  ⨅ v : NumberField.InfinitePlace E, (Units.posSubgroup ℝ).comap
    ((Units.map (v.embedding_of_isReal (IsTotallyReal.isReal v)).toMonoidHom).comp
      (integerUnitToField E))

omit [NumberField E] in
theorem mem_totallyPositiveIntegerUnits (u : (𝓞 E)ˣ) :
    u ∈ totallyPositiveIntegerUnits E ↔
      ∀ v : NumberField.InfinitePlace E,
        0 < v.embedding_of_isReal (IsTotallyReal.isReal v) (u : E) := by
  simp only [totallyPositiveIntegerUnits, Subgroup.mem_iInf, Subgroup.mem_comap,
    Units.mem_posSubgroup, MonoidHom.comp_apply, Units.coe_map]
  rfl

private abbrev IntegralUnitProduct :=
  ∀ v : Global.FinitePlace E, (v.adicCompletionIntegers E)ˣ

private def completedIntegerUnit (u : (𝓞 E)ˣ) : IntegralUnitProduct E :=
  fun v => Units.map (algebraMap (𝓞 E) (v.adicCompletionIntegers E)).toMonoidHom u

omit [IsTotallyReal E] in
private theorem principalIntegerUnit_decompose (u : (𝓞 E)ˣ) :
    principalIntegerUnit E u =
      infiniteIdelesInclusion E ((ideleProductEquiv E (principalIntegerUnit E u)).1) *
        integralUnitIdeles E (completedIntegerUnit E u) := by
  apply Units.ext
  apply Prod.ext
  · funext v
    change (principalIntegerUnit E u).val.1 v = (principalIntegerUnit E u).val.1 v * 1
    rw [mul_one]
  · apply RestrictedProduct.ext
    intro v
    change algebraMap E (FiniteCompletion E v) (u : E) = 1 *
      (algebraMap (𝓞 E) (v.adicCompletionIntegers E) (u : 𝓞 E) : FiniteCompletion E v)
    rw [one_mul, IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    rfl

private def realCompletionRingEquiv (v : NumberField.InfinitePlace E) : v.Completion ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)

private def positiveInfiniteIdeles : (NumberField.InfinitePlace E → ℝ≥0ˣ) →ₜ* Ideles E := by
  let f (v : NumberField.InfinitePlace E) : ℝ≥0ˣ →* v.Completionˣ :=
    (Units.map (realCompletionRingEquiv E v).symm.toMonoidHom).comp (positiveUnitMap ℝ)
  let g : (NumberField.InfinitePlace E → ℝ≥0ˣ) →ₜ* (∀ v : NumberField.InfinitePlace E, v.Completionˣ) :=
    { toFun := fun x v => f v (x v)
      map_one' := funext fun v => map_one (f v)
      map_mul' := fun x y => funext fun v => map_mul (f v) (x v) (y v)
      continuous_toFun := continuous_pi fun v => by
        have h := (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal v)).symm.continuous
        exact ((h.units_map _).comp (continuous_positiveUnitMap ℝ)).comp (continuous_apply v) }
  let assemble : (∀ v : NumberField.InfinitePlace E, v.Completionˣ) →ₜ* (InfiniteAdeles E)ˣ :=
    ContinuousMonoidHom.toContinuousMonoidHom ContinuousMulEquiv.piUnits.symm
  exact (infiniteIdelesInclusion E).comp (assemble.comp g)

private theorem infiniteIdelesInclusion_sq_mem (U : OpenSubgroup (Ideles E))
    (x : (InfiniteAdeles E)ˣ) : infiniteIdelesInclusion E (x ^ 2) ∈ U := by
  have : ConnectedSpace ℝ≥0ˣ :=
    (Nonneg.unitsHomeomorphPos ℝ).connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ))))
  let f := positiveInfiniteIdeles E
  have hone : (1 : NumberField.InfinitePlace E → ℝ≥0ˣ) ∈ f ⁻¹' (U : Set (Ideles E)) := by
    change f 1 ∈ U
    rw [map_one]
    exact U.one_mem
  have hU : f ⁻¹' (U : Set (Ideles E)) = Set.univ :=
    (U.isClopen.preimage f.continuous).eq_univ ⟨1, hone⟩
  let ρ := realCompletionRingEquiv E
  let r (v : NumberField.InfinitePlace E) : ℝ≥0ˣ :=
    (Nonneg.unitsEquivPos ℝ).symm ⟨(ρ v (x.val v)) ^ 2,
      sq_pos_of_ne_zero ((ρ v).map_ne_zero_iff.mpr (ContinuousMulEquiv.piUnits x v).ne_zero)⟩
  have hr : f r = infiniteIdelesInclusion E (x ^ 2) := by
    apply congrArg (infiniteIdelesInclusion E)
    apply Units.ext
    funext v
    apply (ρ v).injective
    change ρ v ((ρ v).symm ((r v : ℝ≥0) : ℝ)) = ρ v (x.val v ^ 2)
    rw [RingEquiv.apply_symm_apply, map_pow]
    rfl
  rw [← hr]
  change r ∈ f ⁻¹' (U : Set (Ideles E))
  rw [hU]
  trivial

/-- An open subgroup contains all principal integer units raised to a common
positive exponent, which also makes these powers totally positive. -/
theorem exists_principalIntegerUnit_pow_mem (U : OpenSubgroup (Ideles E)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ u : (𝓞 E)ˣ,
      u ^ n ∈ totallyPositiveIntegerUnits E ∧ principalIntegerUnit E (u ^ n) ∈ U := by
  let (v : Global.FinitePlace E) : CompactSpace (v.adicCompletionIntegers E)ˣ := by
    let : CompactSpace (v.adicCompletionIntegers E) :=
      isCompact_iff_compactSpace.mp (isCompact_adicCompletionIntegers E v)
    infer_instance
  let V := U.comap (integralUnitIdeles E).toMonoidHom (integralUnitIdeles E).continuous
  let m := Nat.card (IntegralUnitProduct E ⧸ V.toSubgroup)
  have hm : 0 < m := Nat.card_pos
  refine ⟨2 * m, mul_ne_zero (by decide) hm.ne', fun u => ⟨?_, ?_⟩⟩
  · rw [mem_totallyPositiveIntegerUnits]
    intro v
    rw [NumberField.Units.coe_pow, map_pow, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero ((map_ne_zero
      (v.embedding_of_isReal (IsTotallyReal.isReal v))).mpr (NumberField.Units.coe_ne_zero u))) _
  · let a := (ideleProductEquiv E (principalIntegerUnit E u)).1
    let c := completedIntegerUnit E u
    have hV : c ^ m ∈ V.toSubgroup := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' V.toSubgroup (c ^ m) = 1
      rw [map_pow]
      exact pow_card_eq_one'
    have hc : integralUnitIdeles E c ^ m ∈ U := by
      rw [← map_pow]
      exact hV
    have hi : infiniteIdelesInclusion E a ^ (2 * m) ∈ U := by
      rw [pow_mul, ← map_pow]
      exact U.toSubgroup.pow_mem (infiniteIdelesInclusion_sq_mem E U a) _
    have hf : integralUnitIdeles E c ^ (2 * m) ∈ U := by
      rw [mul_comm 2 m, pow_mul]
      exact U.toSubgroup.pow_mem hc _
    rw [map_pow, principalIntegerUnit_decompose, mul_pow]
    exact U.toSubgroup.mul_mem hi hf

end Langlands.BaseChange.Unitary
