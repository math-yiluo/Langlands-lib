import Langlands.Covering.KazhdanPatterson.KPFiniteTateFactor
import Langlands.Covering.KazhdanPatterson.KPPartialHeckeFactor

/-! # The finite spherical factor as a Tate quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain Langlands.Global ValuativeRel KTheory
open GlobalClassFieldTheory.Reciprocity
open LocalFactor.PadicAbelian (lFactor uniformizerUnit)
open scoped WithZero

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] (v : Langlands.Global.FinitePlace K)

local notation "E" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "T" => CompletionPadic.topologicalData v
local notation "e" => finitePlaceCompletionRingEquiv v

/-- A finite Hecke component in the coordinates of the Hilbert completion. -/
def kpFiniteHeckeComponent (χ : HeckeCharacter K) : Eˣ →* ℂˣ :=
  (χ.finiteComponent v).toMonoidHom.comp (Units.map (e).toMonoidHom)

/-- The transported Hecke uniformizer has additive order one. -/
theorem kpFiniteUniformizer_ord : FML.ord E (kpFiniteUniformizer v : E) = 1 := by
  let w := FML.normalizedMultiplicativeValuation E
  let π := kpFiniteUniformizer v
  have hπ := kpFiniteUniformizer_isUniformizingElement v
  have hwπ : w π < 1 := by
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E (valuation E (π : E)) < 1
    rw [← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E)]
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E).strictMono hπ.1
  have hne : w π ≠ 0 := w.ne_zero_iff.mpr π.ne_zero
  obtain ⟨x, hx⟩ :=
    FML.normalizedMultiplicativeValuation_surjective E (WithZero.exp (-1))
  have hx₀ : x ≠ 0 := w.ne_zero_iff.mp (by rw [hx]; exact WithZero.exp_ne_zero)
  obtain ⟨k, hk⟩ := hπ.2 x hx₀
  have hk' : w x = w π ^ k := by
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E (valuation E x) =
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E (valuation E (π : E)) ^ k
    rw [hk, map_zpow₀]
  have hlog : WithZero.log (w π) < 0 := by
    rw [← WithZero.exp_log hne, WithZero.exp_lt_one_iff] at hwπ
    exact hwπ
  have hmul : k * WithZero.log (w π) = -1 := by
    rw [hx, ← WithZero.exp_log hne, ← WithZero.exp_zsmul, WithZero.exp_inj] at hk'
    exact hk'.symm
  have hlog' : WithZero.log (w π) = -1 :=
    (Int.eq_one_or_neg_one_of_mul_eq_neg_one' hmul).elim (fun h => h.2)
      (fun h => (by omega : False).elim)
  rw [FML.ord_of_ne_zero E π.ne_zero]
  change ((-WithZero.log (w π) : ℤ) : WithTop ℤ) = 1
  rw [hlog']
  rfl

private theorem finitePlace_residueCardinality :
    LocalField.residueCardinality E = Ideal.absNorm v.asIdeal := by
  rw [LocalField.residueCardinality, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact finitePlaceCompletion_residueField_card v

/-- The residue-normalized absolute value of the Hilbert completion is the
finite component of the idele norm in Hecke coordinates. -/
theorem kpAbsoluteValueCharacter_finiteCompletion :
    kpAbsoluteValueCharacter E = kpFiniteHeckeComponent v (HeckeCharacter.normPower K 1) := by
  let φ : Eˣ →* ℂˣ := kpAbsoluteValueCharacter E
  let ψ := kpFiniteHeckeComponent v (HeckeCharacter.normPower K 1)
  have hψ (a : Eˣ) : (ψ a : ℂ) = (‖e (a : E)‖ : ℂ) := by
    change ((HeckeCharacter.normPower K 1).finiteComponent v
      (Units.map (e).toMonoidHom a) : ℂ) = _
    rw [HeckeCharacter.normPower_finiteComponent, one_mul, ← Complex.ofReal_exp]
    exact congrArg Complex.ofReal (Real.exp_log (norm_pos_iff.mpr ((map_ne_zero e).mpr a.ne_zero)))
  have hu (a : Eˣ) (ha : a ∈ FML.unitGroup E) : φ a = ψ a := by
    have hv := (Valuation.mem_unitGroup_iff E (valuation E) a).mp ha
    have hnorm : ‖(a : E)‖ = 1 := by
      rw [← norm_one (α := E)]
      exact le_antisymm
        ((finitePlaceCompletion_vle_iff v _ _).mp ((valuation E).vle_one_iff.mpr hv.le))
        ((finitePlaceCompletion_vle_iff v _ _).mp ((valuation E).one_vle_iff.mpr hv.ge))
    have hmap : ‖e (a : E)‖ = ‖(a : E)‖ :=
      (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero (map_zero e) _
    apply Units.ext
    change (kpAbsoluteValueCharacter E a : ℂ) = (ψ a : ℂ)
    rw [kpAbsoluteValueCharacter_apply, LocalField.residueNormalizedAbsoluteValue_unit E a ha,
      hψ, hmap, hnorm]
  have hπ : φ (kpFiniteUniformizer v) = ψ (kpFiniteUniformizer v) := by
    have hnorm : ‖e (kpFiniteUniformizer v : E)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
      change ‖((Units.map (e).toMonoidHom (kpFiniteUniformizer v) :
        (FiniteCompletion K v)ˣ) : FiniteCompletion K v)‖ = _
      rw [kpFiniteUniformizer_map]
      exact HeckeEulerProduct.norm_uniformizerUnit v
    apply Units.ext
    change (kpAbsoluteValueCharacter E (kpFiniteUniformizer v) : ℂ) =
      (ψ (kpFiniteUniformizer v) : ℂ)
    rw [kpAbsoluteValueCharacter_apply,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one E (kpFiniteUniformizer_ord v),
      finitePlace_residueCardinality v, hψ, hnorm]
  apply MonoidHom.ext
  intro a
  change φ a = ψ a
  obtain ⟨k, hk⟩ := (kpFiniteUniformizer_isUniformizingElement v).2 (a : E) a.ne_zero
  let b := a / kpFiniteUniformizer v ^ k
  have hb : b ∈ FML.unitGroup E := by
    apply (Valuation.mem_unitGroup_iff E (valuation E) b).mpr
    dsimp only [b]
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, map_div₀, map_zpow₀,
      hk, div_self (zpow_ne_zero _
      ((valuation E).ne_zero_iff.mpr (kpFiniteUniformizer v).ne_zero))]
  have ha : a = b * kpFiniteUniformizer v ^ k := by simp [b]
  rw [ha, map_mul, map_mul, map_zpow, map_zpow, hu b hb, hπ]

/-- Multiplying by the local absolute value changes the reciprocal Tate
factor from parameter zero to parameter one. -/
theorem kpInverseTateFactor_absoluteValue_finiteCompletion (χ : HeckeCharacter K) :
    kpInverseTateFactor (kpFiniteUniformizer v)
      (kpAbsoluteValueCharacter E * kpFiniteHeckeComponent v χ) =
    (lFactor T (χ.finiteComponent v) 1)⁻¹ := by
  have hmul : kpAbsoluteValueCharacter E * kpFiniteHeckeComponent v χ =
      kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K 1) := by
    rw [kpAbsoluteValueCharacter_finiteCompletion]
    apply MonoidHom.ext
    intro a
    let b := Units.map (e).toMonoidHom a
    change (HeckeCharacter.normPower K 1).finiteComponent v b * χ.finiteComponent v b =
      (χ * HeckeCharacter.normPower K 1).finiteComponent v b
    rw [HeckeCharacter.finiteComponent_mul]
    exact mul_comm _ _
  rw [hmul, kpFiniteHeckeComponent, kpInverseTateFactor_finiteCompletion,
    finiteTateFactor_mul_normPower, zero_add]

end Langlands.KazhdanPatterson
