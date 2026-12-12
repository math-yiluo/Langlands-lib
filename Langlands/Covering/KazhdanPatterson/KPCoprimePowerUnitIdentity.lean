import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization

/-! # The unit orbital identity for powers approaching the identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory QuotientIntegration TraceFormula
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The powers of `g` with exponents `q ^ j` converge to the identity for some positive
integer `q` coprime to `n`. -/
def HasCoprimePowersTendingToOne (n : ℕ) (g : G) : Prop :=
  ∃ q : ℕ, 0 < q ∧ n.Coprime q ∧ Tendsto (fun j : ℕ => g ^ (q ^ j)) atTop (𝓝 1)

omit [TopologicalSpace G] in
private theorem mem_subgroup_of_coprime_powers (J : Subgroup G) {g : G} {n m : ℕ}
    (hnm : n.Coprime m) (hn : g ^ n ∈ J) (hm : g ^ m ∈ J) : g ∈ J := by
  have hbez := Nat.gcd_eq_gcd_ab n m
  rw [hnm.gcd_eq_one, Nat.cast_one] at hbez
  rw [← zpow_one g, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact J.mul_mem (J.zpow_mem hn _) (J.zpow_mem hm _)

/-- If powers with exponents `q ^ j` converge to the identity and `q` is coprime to `n`,
membership in an open subgroup is unchanged by raising the element to the `n`-th power. -/
theorem pow_mem_openSubgroup_iff_of_tendsto_coprime (J : OpenSubgroup G) {g : G} {n q : ℕ}
    (hnq : n.Coprime q) (hg : Tendsto (fun j : ℕ => g ^ (q ^ j)) atTop (𝓝 1)) :
    g ^ n ∈ J ↔ g ∈ J := by
  refine ⟨fun hn => ?_, fun h => J.toSubgroup.pow_mem h n⟩
  obtain ⟨j, hj⟩ := (hg.eventually (J.isOpen.mem_nhds J.one_mem)).exists
  exact mem_subgroup_of_coprime_powers J.toSubgroup (hnq.pow_right j) hn hj

end OpenSubgroup

section Cover

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "K" => integralSubgroup (Fin r) (FML.ringOfIntegers F)

private theorem kpCoveredIntegralUnitFunction_star_eq (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hK : D.base.toSubgroup = K) (ε : rootsOfUnity n F →* ℂˣ) (g : G)
    (hP : g ^ n ∈ D.base ↔ g ∈ D.base)
    (hLift : ∀ hg : g ∈ D.base,
      kpTwistedStarMap hn κ H c g = D.lift ((⟨g, hg⟩ : D.base) ^ n)) :
    kpCoveredIntegralUnitFunction _ D ε (kpTwistedStarMap hn κ H c g) =
      kpIntegralUnitFunction g := by
  classical
  let σ := κ.pointwiseMul (determinantTwist H c)
  let δ := kpTwistedStarMap hn κ H c g
  have hδ : projection σ δ = g ^ n := projection_kpTwistedStarMap hn κ H c g
  have hG : g ∈ D.base ↔ g ∈ K := by
    change g ∈ D.base.toSubgroup ↔ g ∈ K
    rw [hK]
  by_cases hg : g ∈ D.base
  · have hδK : projection σ δ ∈ D.base := hδ.symm ▸ hP.mpr hg
    let k : D.base := ⟨g, hg⟩
    have hk : (⟨projection σ δ, hδK⟩ : D.base) = k ^ n := Subtype.ext hδ
    change kpCoveredIntegralUnitFunction σ D ε δ = kpIntegralUnitFunction g
    rw [kpCoveredIntegralUnitFunction, dite_eq_left hδK, kpIntegralUnitFunction,
      ite_eq_left (hG.mp hg)]
    dsimp only
    rw [hk, show δ = D.lift (k ^ n) from hLift hg, mul_inv_cancel]
    simp
  · have hδK : projection σ δ ∉ D.base := fun h => hg (hP.mp (hδ ▸ h))
    change kpCoveredIntegralUnitFunction σ D ε δ = kpIntegralUnitFunction g
    rw [kpCoveredIntegralUnitFunction, dite_eq_right hδK, kpIntegralUnitFunction,
      ite_eq_right (fun h => hg (hG.mpr h))]

/-- If the star lift agrees with the split lift of the power at integral conjugates of `g`,
coprime powers tending to the identity give equal unit orbital integrands. Equality of the
Weyl factors then gives equality of the normalized orbital integrals. -/
theorem kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hK : D.base.toSubgroup = K) (ε : rootsOfUnity n F →* ℂˣ) (g : G)
    (hg : HasCoprimePowersTendingToOne n g)
    (hLift : ∀ (x : G) (hx : x⁻¹ * g * x ∈ D.base),
      kpTwistedStarMap hn κ H c (x⁻¹ * g * x) = D.lift ((⟨_, hx⟩ : D.base) ^ n))
    (hΔ : kpWeylDiscriminantFactor (g ^ n) = kpWeylDiscriminantFactor g) :
    KPHeckeIntegralIdentity _ kpIntegralUnitFunction (kpCoveredIntegralUnitFunction _ D ε) g
      (kpTwistedStarMap hn κ H c g) := by
  let σ := κ.pointwiseMul (determinantTwist H c)
  obtain ⟨q, _, hnq, hTop⟩ := hg
  intro ν _ _
  rw [hΔ]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  let x : G := Quotient.out a
  change kpCoveredIntegralUnitFunction σ D ε
    ((sectionMap σ x)⁻¹ * kpTwistedStarMap hn κ H c g * sectionMap σ x) =
    twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction a
  rw [← kpTwistedStarMap_conj hn κ H c]
  have hp (j : ℕ) : (x⁻¹ * g * x) ^ (q ^ j) = x⁻¹ * g ^ (q ^ j) * x := by
    simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := g) (i := q ^ j))
  have hTop' : Tendsto (fun j : ℕ => (x⁻¹ * g * x) ^ (q ^ j)) atTop (𝓝 1) := by
    simpa only [hp, mul_one, inv_mul_cancel] using
      (hTop.const_mul x⁻¹).mul_const x
  rw [kpCoveredIntegralUnitFunction_star_eq hn κ H c D hK ε _
    (pow_mem_openSubgroup_iff_of_tendsto_coprime D.base hnq hTop') (hLift x)]
  exact congrArg (twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction) (Quotient.out_eq a)

/-- In odd degree the corrected star lift of an element of the integral subgroup is the
split lift of its `n`-th power. -/
theorem kpTwistedStarMap_eq_split_pow_of_odd (hn : (n : F) ≠ 0) (hodd : Odd n)
    (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))) (k : D.base) :
    kpTwistedStarMap hn κ H c k.val = D.lift (k ^ n) := by
  let σ := κ.pointwiseMul (determinantTwist H c)
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨m, hm⟩ := hodd
  have hchoose : n * (n - 1) / 2 = n * m := by
    rw [show n - 1 = 2 * m by omega, show n * (2 * m) = 2 * (n * m) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  have hcorr : kpDeterminantStarCorrection H c k.val = 1 := by
    rw [kpDeterminantStarCorrection, hchoose, Nat.cast_mul,
      show -(c * ((n : ℤ) * (m : ℤ))) = (n : ℤ) * (-(c * (m : ℤ))) by ring,
      zpow_mul, zpow_natCast, hA, one_zpow]
  rw [kpTwistedStarMap, hcorr, map_one, one_mul, kpStarMap,
    dite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, hm⟩), map_pow,
    pow_eq_kpNthPowerLift σ hA, D.projects]

end Cover

end Langlands.KazhdanPatterson
