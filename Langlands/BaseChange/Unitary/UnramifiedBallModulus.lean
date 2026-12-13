import Langlands.BaseChange.Unitary.UnramifiedHeightShift
import Langlands.BaseChange.Unitary.UnramifiedSimpleRootBalls
import Langlands.BaseChange.Unitary.UnramifiedRootModuli

/-! # The simple modulus from volumes of large balls -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData
attribute [local instance] subgroupMeasurableSpace

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [NonarchimedeanGroup G] [LocallyCompactSpace G]
  {i : Fin R.count} {s : B.WeylRepresentative}

namespace HeightShift

private theorem volume (q : ℕ) (u : RankOneKind) (a : ℕ) :
    (u.qRoot q : ℝ≥0∞) ^ (2 * a) * (u.qHalf q : ℝ≥0∞) ^ (2 * a / 2) =
      ((q : ℝ≥0∞) ^ u.weightedMultiplicity) ^ (2 * a) := by
  rw [show 2 * a / 2 = a by omega, pow_mul, ← mul_pow, pow_mul _ 2 a]
  congr 1
  cases u <;> simp [RankOneKind.qRoot, RankOneKind.qHalf, RankOneKind.residueDegree,
    RankOneKind.weightedMultiplicity, two_mul, pow_add, pow_two]

theorem scale (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) (m : B.borel.M) (a : ℕ) (ha : value i m = 2 * a) :
    (B.radicalModulus D.normalizes_opposite s m : ℝ≥0) *
      ((T.q : ℝ≥0) ^ (R.kind i).weightedMultiplicity) ^ (2 * a) = 1 := by
  obtain ⟨d, hd, hv⟩ := hb i hi s hs
  obtain ⟨b, hp⟩ := preimage hB D hi hs m (2 * a) (by exact_mod_cast ha) d hd
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical s)
  let μ := levelHaarOn B.level _ (B.isClosed_intertwiningRadical s)
  have he := mulEquivHaarChar_smul_preimage μ (X := {x | d x ≤ 2 * b})
    (HaarModulus.normalizerConj (B.intertwiningRadical s)
      ⟨m, le_normalizer_intertwiningRadical D.normalizes_opposite s m.property⟩)
  unfold μ at he
  rw [hp (2 * b) (by omega), ← mul_add, (hv _).2, (hv _).2, volume, volume,
    mul_add, pow_add] at he
  have h := congrArg ENNReal.toNNReal he
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe, ENNReal.toNNReal_pow, ENNReal.toNNReal_natCast] at h
  have hq : 0 < T.q := lt_trans Nat.zero_lt_one T.one_lt_q
  apply mul_right_cancel₀ (show ((T.q : ℝ≥0) ^ (R.kind i).weightedMultiplicity) ^ (2 * b) ≠ 0
    by positivity)
  rw [one_mul, mul_assoc, mul_comm _ (_ ^ (2 * b))]
  exact h

/-- The factor on the simple subgroup accounts for the change in half modulus. -/
theorem comparison (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D)
    (hd : UnramifiedRadicalDecomposition R M D) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) (hsq : s.classOf * s.classOf = 1) (m : B.borel.M) :
    NNReal.sqrt (B.borel.modulus (B.leviConj s.element m) : ℝ≥0) *
      (B.radicalModulus D.normalizes_opposite s m : ℝ≥0) = NNReal.sqrt (B.borel.modulus m : ℝ≥0) := by
  let l := B.leviConj s.element m
  have hz : value i (l * m) = 2 * (0 : ℕ) := by rw [value_mul, value_conj hs]; simp
  have h := scale hB hb hi hs (l * m) 0 hz
  simp only [map_mul, Units.val_mul, mul_zero, pow_zero, mul_one] at h
  symm
  apply NNReal.sqrt_eq_iff_eq_sq.mpr
  rw [mul_pow, NNReal.sq_sqrt, ModulusProduct.modulus hd hi hs m,
    ModulusProduct.modulus hd hi hs _, ModulusProduct.cell_invariant D hsq,
    mul_assoc, sq, ← mul_assoc (B.radicalModulus _ s _ : ℝ≥0), h, one_mul]

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
private theorem coroot_level (hs : s.classOf = R.reflection i) :
    let t := T.atUniformizer (R.coroot i)
    (B.leviConj s.element t * t : B.borel.M) ∈ B.torusLevel.subgroup := by
  intro t
  rw [← T.ker_valuation, MonoidHom.mem_ker, map_mul, valuation_conj (R := R), hs]
  unfold t TorusCoordinates.atUniformizer
  rw [T.valuation_uniformizer]
  have he : R.action (R.reflection i) (Multiplicative.ofAdd (R.coroot i)) =
      (Multiplicative.ofAdd (R.coroot i))⁻¹ := by
    apply Multiplicative.toAdd.injective
    rw [R.reflection_action, R.coroot_pairing]
    change R.coroot i - (2 : ℤ) • R.coroot i = -R.coroot i
    abel
  apply (R.action (R.reflection i)).injective
  rw [map_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, he, map_one]
  exact mul_inv_cancel _

theorem uniformizer (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D)
    (hd : UnramifiedRadicalDecomposition R M D) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) (hsq : s.classOf * s.classOf = 1) :
    (B.borel.halfModulus (T.atUniformizer (R.coroot i)) : ℂ) =
      ((T.q : ℂ) ^ (R.kind i).weightedMultiplicity)⁻¹ := by
  let t := T.atUniformizer (R.coroot i)
  let l := B.leviConj s.element t
  have hk : B.borel.halfModulus (l * t) = 1 :=
    HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen B.borel.U B.borel.M
      B.borel.closed_U B.borel.normalizes B.borel.closed_M B.level.openSubgroup
      B.level.isCompact (coroot_level hs)
  have hp : NNReal.sqrt (B.borel.modulus l : ℝ≥0) * NNReal.sqrt (B.borel.modulus t : ℝ≥0) = 1 := by
    have he := congrArg Units.val hk
    rw [map_mul, Units.val_mul, B.borel.halfModulus_apply, B.borel.halfModulus_apply,
      Units.val_one] at he
    exact_mod_cast he
  have hv : value i t = 2 * (1 : ℕ) := by
    unfold value t TorusCoordinates.atUniformizer
    rw [T.valuation_uniformizer]
    simpa using R.coroot_pairing i
  have hδ := scale hB hb hi hs t 1 hv
  have hm := comparison hB hb hd hi hs hsq t
  have he : (B.borel.modulus t : ℝ≥0) = (B.radicalModulus D.normalizes_opposite s t : ℝ≥0) := by
    calc
      _ = NNReal.sqrt (B.borel.modulus t : ℝ≥0) * NNReal.sqrt (B.borel.modulus t : ℝ≥0) :=
        (NNReal.mul_self_sqrt _).symm
      _ = _ := by nth_rw 1 [← hm]; rw [mul_right_comm, hp, one_mul]
  have hx : NNReal.sqrt (B.borel.modulus t : ℝ≥0) =
      ((T.q : ℝ≥0) ^ (R.kind i).weightedMultiplicity)⁻¹ := by
    rw [NNReal.sqrt_eq_iff_eq_sq, inv_pow, he]
    apply eq_inv_of_mul_eq_one_left
    exact hδ
  rw [B.borel.halfModulus_apply, hx]
  simp [NNReal.coe_inv]

end HeightShift

/-- The root modulus identities follow from the balls and radical splitting. -/
theorem rootModuli_of_balls (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D)
    (hd : UnramifiedRadicalDecomposition R M D)
    (hsq : ∀ j, R.reflection j * R.reflection j = 1) : UnramifiedRootModuli R M D := by
  refine ⟨fun n => D.radical_unimodular (B.isClosed_intertwiningRadical n) inf_le_left,
    D.normalizes_opposite, ?_⟩
  intro j hj n hn
  have hn₂ : n.classOf * n.classOf = 1 := by rw [hn, hsq]
  refine ⟨HeightShift.uniformizer hB hb hd hj hn hn₂, ?_⟩
  intro m
  rw [B.borel.halfModulus_apply, B.borel.halfModulus_apply]
  exact_mod_cast HeightShift.comparison hB hb hd hj hn hn₂ m

end Langlands.BaseChange.Unitary.PrincipalSeries
