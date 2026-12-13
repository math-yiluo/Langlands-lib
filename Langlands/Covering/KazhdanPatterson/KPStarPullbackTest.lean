import Langlands.Covering.KazhdanPatterson.KPRegularPowerCompactness
import Langlands.Covering.KazhdanPatterson.KPStarPullbackMatching
import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # Schwartz–Bruhat pullback on regular powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open GeneralLinear.Iwasawa (diagonalUnits)
open JacquetLanglands (IsRegularSemisimple)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

/-- Regularity of a power implies regularity of its root. -/
theorem kpRegular_of_regular_pow {F : Type} [Field F] {r n : ℕ} {x : GeneralLinear r F}
    (hx : IsRegularSemisimple (x ^ n)) : IsRegularSemisimple x := by
  let E := AlgebraicClosure F
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let A := (φ (x ^ n)).val
  have hsep : A.charpoly.Separable := by
    change ((x ^ n).val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hx.map
  obtain ⟨w, d, hd, hw⟩ :=
    BaseChange.WeylTorus.exists_mul_eq_diagonal_mul A hsep (IsAlgClosed.splits _)
  let b := w * φ x * w⁻¹
  have hb : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (x ^ n) * w⁻¹ by
      rw [map_pow φ]
      exact conj_pow (a := w) (b := φ x) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hcomm : b.val * Matrix.diagonal d = Matrix.diagonal d * b.val := by
    rw [← hb]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have he := BaseChange.WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
  have hdiag : IsRegularSemisimple b := by
    change b.val.charpoly.Separable
    rw [he, Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    rw [Units.val_pow_eq_pow_val, he, Matrix.diagonal_pow] at hb
    have hpow (i : Fin r) : b.val.diag i ^ n = d i := by
      simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply] using congrArg (fun M => M i i) hb
    intro i j hij
    apply hd
    rw [← hpow, ← hpow, hij]
  have hφ : IsRegularSemisimple (φ x) := by
    simpa [b, mul_assoc] using BaseChange.isRegularSemisimple_conj hdiag w
  change (x.val.map (algebraMap F E)).charpoly.Separable at hφ
  rw [Matrix.charpoly_map, Polynomial.separable_map] at hφ
  exact hφ

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}

open scoped WithZeroTopology in
/-- The Weyl factor is locally constant and nonzero at regular elements. -/
theorem kpWeylFactor_regular {x : GeneralLinear r F} (hx : IsRegularSemisimple x) :
    (kpWeylDiscriminantFactor x : ℂ) ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, kpWeylDiscriminantFactor y = kpWeylDiscriminantFactor x := by
  have hd := BaseChange.det_ordinaryWeylDifferential x hx
  have h0 : BaseChange.weylDiscriminant x ≠ 0 := hd.2 ▸ hd.1.ne_zero
  refine ⟨Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (AbsoluteValue.pos _ h0)).ne', ?_⟩
  let v := ValuativeRel.valuation F
  have hv : Continuous (fun y : GeneralLinear r F => v (BaseChange.weylDiscriminant y)) :=
    IsValuativeTopology.continuous_valuation.comp BaseChange.continuous_weylDiscriminant
  have hv₀ := v.ne_zero_iff.mpr h0
  filter_upwards [(hv.tendsto x).eventually
    (WithZeroTopology.singleton_mem_nhds_of_ne_zero hv₀)] with y hy
  have hy' : v (BaseChange.weylDiscriminant y) = v (BaseChange.weylDiscriminant x) := hy
  have hval : FML.normalizedMultiplicativeValuation F (BaseChange.weylDiscriminant y) =
      FML.normalizedMultiplicativeValuation F (BaseChange.weylDiscriminant x) :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) hy'
  have hne := v.ne_zero_iff.mp (hy' ▸ hv₀ : v (BaseChange.weylDiscriminant y) ≠ 0)
  unfold kpWeylDiscriminantFactor
  rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F hne,
    LocalField.residueNormalizedAbsoluteValue_of_ne_zero F h0, hval]

variable (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "σ" => κ.pointwiseMul (determinantTwist H c)

theorem continuous_kpTwistedStarMap_of_odd (D : LocalSplitData (projection σ)) (ho : Odd n) :
    letI := D.topology
    Continuous (kpTwistedStarMap hn κ H c) := by
  let := D.topology
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨m, hm⟩ := ho
  have hm' : n.choose 2 = n * m := by
    rw [Nat.choose_two_right, show n - 1 = 2 * m by omega,
      show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_cancel_left _ two_pos]
  have he : kpTwistedStarMap hn κ H c = kpNthPowerLift σ n := by
    funext x
    have hc : kpDeterminantStarCorrection H c x = 1 := by
      unfold kpDeterminantStarCorrection
      rw [← Nat.choose_two_right, hm', Nat.cast_mul,
        show -(c * ((n : ℤ) * (m : ℤ))) = (n : ℤ) * (-(c * (m : ℤ))) by ring,
        zpow_mul, zpow_natCast, hA, one_zpow]
    unfold kpTwistedStarMap kpStarMap
    rw [hc, map_one, one_mul, dite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, hm⟩)]
  rw [he]
  exact continuous_kpNthPowerLift σ D hA

/-- Pullback with the coefficient sum and the ratio of Weyl factors. -/
def kpStarPullback [Fintype (rootsOfUnity n F)] (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ft : (σ).Extension → ℂ) (x : GeneralLinear r F) : ℂ :=
  (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
    (∑ a : rootsOfUnity n F, ft (inl σ a * kpTwistedStarMap hn κ H c x) * (ε.val a : ℂ)) /
      (kpWeylDiscriminantFactor x : ℂ)

theorem kpStarPullback_mem [NeZero n] [Fintype (rootsOfUnity n F)]
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    ∀ ft : SchwartzBruhat (σ).Extension,
    (∀ y, ft y ≠ 0 → IsRegularSemisimple (projection σ y)) →
    (∀ x, IsRegularSemisimple (x ^ n) → ContinuousAt (kpTwistedStarMap hn κ H c) x) →
    kpStarPullback hn κ H c ε ft ∈ schwartzBruhatSubmodule (GeneralLinear r F) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  intro ft hreg hstar
  let S := Function.support (ft : (σ).Extension → ℂ)
  have hs : IsClosed S := (ft.locallyConstant.isOpen_fiber 0).isClosed_compl
  have hS : IsCompact S := by
    have hk : IsCompact (closure S) := ft.hasCompactSupport
    rwa [hs.closure_eq] at hk
  let C := projection σ '' S
  have hC : IsCompact C := hS.image D.continuous_projection
  have hc : ∀ z ∈ C, IsRegularSemisimple z := by
    rintro z ⟨y, hy, rfl⟩
    exact hreg y hy
  let K := {x : GeneralLinear r F | x ^ n ∈ C}
  have hK : IsCompact K := kpRegularPowerCompactness (NeZero.ne n) C hC hc
  have hz (x : GeneralLinear r F) (hx : x ∉ K) : kpStarPullback hn κ H c ε ft x = 0 := by
    have ht (a : rootsOfUnity n F) : ft (inl σ a * kpTwistedStarMap hn κ H c x) = 0 := by
      by_contra ht
      exact hx ⟨_, ht, by rw [map_mul, NormalizedTwoCocycle.Extension.projection_inl,
        one_mul, projection_kpTwistedStarMap]⟩
    simp [kpStarPullback, ht]
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr ?_, HasCompactSupport.intro hK hz⟩
  intro x
  by_cases hx : x ∈ K
  · have hr := hc _ hx
    have ht : ∀ᶠ y in 𝓝 x, ∀ a : rootsOfUnity n F,
        ft (inl σ a * kpTwistedStarMap hn κ H c y) = ft (inl σ a * kpTwistedStarMap hn κ H c x) := by
      refine eventually_all.mpr fun a => ?_
      have h : ContinuousAt (fun y => inl σ a * kpTwistedStarMap hn κ H c y) x :=
        continuousAt_const.mul (hstar x hr)
      exact h.eventually (ft.locallyConstant.eventually_eq _)
    filter_upwards [ht, (kpWeylFactor_regular (kpRegular_of_regular_pow hr)).2,
      ((continuous_id.pow n).tendsto x).eventually (kpWeylFactor_regular hr).2] with y hy h1 h2
    change kpWeylDiscriminantFactor (y ^ n) = kpWeylDiscriminantFactor (x ^ n) at h2
    simp only [kpStarPullback, hy, h1, h2]
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [hz y hy, hz x hx]

/-- Construction of matching linear test functions in odd degree, and also in
even degree given continuity of the corrected star map at regular powers. -/
def KPStarPullbackTestStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)], 0 < r →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ →
    let τ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, τ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    Odd n ∨ (∀ x, IsRegularSemisimple (x ^ n) → ContinuousAt (kpTwistedStarMap hn κ H c) x) →
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center τ.Extension)]
      [BorelSpace (Subgroup.center τ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center τ.Extension), ν.IsHaarMeasure ∧
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ft : SchwartzBruhat τ.Extension),
        (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularSemisimple (projection τ y)) →
        ∃ f : SchwartzBruhat (GeneralLinear r F),
          (∀ x, f x = kpStarPullback hn κ H c ε ft x) ∧
          ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft

theorem kpStarPullbackTest : KPStarPullbackTestStatement := by
  intro F _ _ _ _ _ r n _ _ hr hn hζ κ H c hH τ hτ D
  let := D.topology
  intro hd _ _ _ _ μ _
  obtain ⟨ν, hν, hm⟩ := kpStarPullbackMatching hr hn hζ κ H c hH hτ D μ
  refine ⟨ν, hν, fun ε ft ht => ?_⟩
  have hs : ∀ x, IsRegularSemisimple (x ^ n) → ContinuousAt (kpTwistedStarMap hn κ H c) x := by
    rcases hd with ho | hs
    · exact fun _ _ => (continuous_kpTwistedStarMap_of_odd hn κ H c D ho).continuousAt
    · exact hs
  let f : SchwartzBruhat (GeneralLinear r F) :=
    ⟨_, kpStarPullback_mem hn κ H c D ε ft (fun y hy => (ht y hy).2) hs⟩
  refine ⟨f, fun _ => rfl, fun ω hω => hm ε ω hω f ft ft.continuous ft.hasCompactSupport
    (fun y hy => (ht y hy).1) ?_⟩
  intro x hx
  have h0 := (kpWeylFactor_regular (kpRegular_of_regular_pow hx)).1
  change _ = _ * kpStarPullback hn κ H c ε ft x
  rw [kpStarPullback, mul_div_cancel₀ _ h0]

end Langlands.KazhdanPatterson
