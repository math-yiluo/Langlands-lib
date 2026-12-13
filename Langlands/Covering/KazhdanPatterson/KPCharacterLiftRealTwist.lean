import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.Twist.SubquotientProof
import Langlands.AllField.Representation.Induction.NormalizedProductCharacterTwist

/-! # Compatibility of the metaplectic character relation with real twists -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open JacquetLanglands
open scoped NNReal

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

theorem kp_realPowerCharacter_pow (x : GeneralLinear r F) (s : ℝ) :
    realPowerCharacter (determinantNorm F r) s (x ^ n) =
      realPowerCharacter (determinantNorm F r) (n * s) x := by
  apply Units.ext
  rw [coe_realPowerCharacter, coe_realPowerCharacter, map_pow, Units.val_pow_eq_pow_val,
    NNReal.coe_pow, Real.rpow_mul (NNReal.coe_nonneg _), Real.rpow_natCast]

theorem kp_realPowerCharacter_scalarPowerLift
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (s : ℝ) (x : Fˣ) :
    kpRealPowerCharacter (projection G) s (scalarPowerLift G n x) =
      realPowerCharacter (determinantNorm F r) (n * s) (scalar x) := by
  rw [kpRealPowerCharacter, MonoidHom.comp_apply, projection_scalarPowerLift, map_pow,
    kp_realPowerCharacter_pow]

/-- The factor on the cover at the corrected star lift agrees with the factor
on each linear root when the latter exponent is multiplied by `n`. -/
theorem IsKPCharacterLift.realTwist
    {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε πt π) (s : ℝ) :
    IsKPCharacterLift hn K H c D ε
      (realPowerTwist ((determinantNorm F r).comp (projection
        (K.pointwiseMul (determinantTwist H c)))) s πt)
      (realPowerTwist (determinantNorm F r) (n * s) π) := by
  let G := K.pointwiseMul (determinantTwist H c)
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let χ := kpRealPowerCharacter (projection G) s
  let η := realPowerCharacter (determinantNorm F r) (n * s)
  have hχ := isOpen_ker_kpRealPowerCharacter (projection G) D.continuous_projection s
  have hη := isOpen_ker_realPowerCharacter _ (isOpen_determinantNorm_ker F r) (n * s)
  obtain ⟨hit, hg, hi, hat, ha, hc⟩ := h
  have hat' := (isAdmissible_twist_iff χ πt hχ).mpr hat
  have ha' := (isAdmissible_twist_iff η π hη).mpr ha
  refine ⟨(isIrreducible_twist_iff χ πt).mpr hit, ?_, (isIrreducible_twist_iff η π).mpr hi,
    hat', ha', ?_⟩
  · intro a v
    change (kpRealPowerCharacter (projection G) s (inl G a) : ℂ) • πt (inl G a) v = _
    rw [kpRealPowerCharacter_coefficient (inl G) _ (projection_inl G), Units.val_one, one_smul]
    exact hg a v
  intro x hx
  obtain ⟨a, b, ht, hb, he⟩ := hc x hx
  let u := χ (kpTwistedStarMap hn K H c x)
  refine ⟨(u : ℂ) * a, fun t => (u : ℂ) * b t, ht.twist χ hχ hat', ?_, ?_⟩
  · intro t htx
    have hu : u = η t := by
      change realPowerCharacter (determinantNorm F r) s
        (projection G (kpTwistedStarMap hn K H c x)) = _
      rw [projection_kpTwistedStarMap, ← htx, kp_realPowerCharacter_pow]
    rw [hu]
    exact (hb t htx).twist η hη ha'
  · rw [mul_left_comm _ (u : ℂ) a, he, mul_left_comm (u : ℂ), mul_finsum]
    congr 1
    apply finsum_congr
    intro t
    classical
    rw [finsum_eq_if, finsum_eq_if]
    split <;> ring

/-- Twist the normalized linear product and all its factors by the same exponent. -/
def kpNormalizedProductTwistEquiv (B : BlockShape r) (s : ℝ)
    {V : Fin B.length → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i)) :
    let T := LocalFieldData.ofInstances F
    (realPowerTwist (determinantNorm F r) s (T.normalizedProductInduced B ρ)).Equiv
      (T.normalizedProductInduced B (fun i => realPowerTwist (determinantNorm F (B.size i)) s (ρ i))) :=
  let χ : Induction.SmoothCharacter ℂ Fˣ := ⟨realPowerCharacter (Plancherel.fieldNormUnits F) s,
    isOpen_ker_realPowerCharacter _ ((Plancherel.fieldNormUnits_isLocallyConstant F).isOpen_fiber 1) s⟩
  (LocalFieldData.ofInstances F).normalizedProductDeterminantTwistEquiv B χ ρ

end Langlands.KazhdanPatterson
