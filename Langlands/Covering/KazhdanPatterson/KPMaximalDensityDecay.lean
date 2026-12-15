import Langlands.Covering.KazhdanPatterson.KPChamberDiscriminant
import Langlands.Covering.KazhdanPatterson.KPUnitBlockGeometry
import Langlands.Covering.KazhdanPatterson.KPRootTraceDecay
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform

/-! # Pointwise estimates for the trace density along a maximal ray -/

noncomputable section
namespace Langlands.KazhdanPatterson

open scoped _root_.Topology
open GeneralLinear (BlockShape)
open JacquetLanglands (IsSquareIntegrable IsRegularSemisimple HasCharacterValue)
open Filter LocalFieldTopology BaseChange ValuativeRel
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}

private theorem strict_prefix (B : BlockShape r) (hlen : B.length = 2) (j : ℕ) (hj : 0 < j) :
    ∃ a : Fin B.length → Fˣ, StrictMono (fun i => valuation F (a i : F)) ∧
      B.blockScalarLevi F a = kpPrefixUniformizerBlocks (F := F) B 1 ^ j := by
  let u := (LocalFieldData.ofInstances F).uniformizerUnit
  let b : Fin B.length → Fˣ := fun i => if i.val < 1 then u else 1
  refine ⟨b ^ j, ?_, map_pow (B.blockScalarLevi F) b j⟩
  have hu : valuation F (u : F) < 1 := by
    let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
    have hπ : e (valuation F (u : F)) = WithZero.exp (-1) :=
      (LocalFieldData.ofInstances F).discreteValuation_uniformizer
    rw [← e.strictMono.lt_iff_lt, hπ, map_one, WithZero.exp_lt_one_iff]
    norm_num
  intro i l hil
  simp only [Pi.pow_apply, b, ite_eq_left (show i.val < 1 by omega), ite_eq_right (show ¬ l.val < 1 by omega),
    one_pow, Units.val_one, map_one, Units.val_pow_eq_pow_val, map_pow]
  exact pow_lt_one₀ zero_le hu hj.ne'

private theorem jacquet_modulus (B : BlockShape r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (m : leviPreimage B σ) (y : B.Levi F) (hm : projection σ m.val = B.leviEmbedding F y) :
    (kpBlockJacquetCharacter B σ D hn m : ℂ) =
      (((LocalFieldData.ofInstances F).leviHalfModulus B y)⁻¹ : ℂˣ) := by
  let := D.topology
  let := D.isTopologicalGroup
  let := generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  change (T.inverseHalfModulus m : ℂ) = _
  erw [T.inverseHalfModulus_apply, Units.val_inv_eq_inv_val, LocalFieldData.leviHalfModulus_apply,
    kpParabolicTriple_modulus B σ D hn m y hm]

/-- On the unit-slope locus a weighted root formula and the regular bound
imply decay and domination by the inverse discriminant at the first translate. -/
def KPMaximalDensityDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n] (r : ℕ), 0 < r →
    ∀ (B : BlockShape r), B.length = 2 →
    ∀ (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    haveI := generalLinear_t2Space F r
    haveI := generalLinear_locallyCompactSpace F r
    haveI := generalLinear_totallyDisconnectedSpace F r
    ∀ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear r F)), π.representation.IsIrreducible →
    ∀ (hs : IsSquareIntegrable π.representation) (b : GeneralLinear r F → ℂ),
    (∀ t, IsRegularSemisimple t → HasCharacterValue π.representation hs.isAdmissible t (b t)) →
    ∀ (θ : σ.Extension → ℂ) (A : ℝ), 0 ≤ A →
    (∀ g, IsRegularSemisimple (projection σ g) → ‖θ g‖ * kpWeylDiscriminantFactor (projection σ g) ≤ A) →
    (∀ g, ¬ IsRegularSemisimple (projection σ g) → θ g = 0) →
    (∀ g, IsRegularSemisimple (projection σ g) →
      ∃ w : GeneralLinear r F → ℂ, (∀ t, ‖w t‖ = 1) ∧
      (kpWeylDiscriminantFactor (projection σ g) : ℂ) * θ g =
        ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = projection σ g),
          (kpWeylDiscriminantFactor t : ℂ) * b t * w t) →
    ∀ m : leviPreimage B σ, projection σ m.val ∈ compactSlopeSet r (1 : Fˣ) 1 →
    let t := kpLeviPrefixUniformizerPower σ B 1
    let q : ℂ := kpBlockJacquetCharacter B σ D hn t
    let f (k : ℕ) := q^k * θ (m.val*t.val^k)
    (∀ k, 0 < k → ‖f k‖ ≤ (‖q‖ * A) * ‖(kpWeylDiscriminantFactor (projection σ (m.val*t.val)) : ℂ)⁻¹‖) ∧
      Tendsto f atTop (𝓝 0)

set_option maxHeartbeats 1600000 in
theorem kpMaximalDensityDecay : KPMaximalDensityDecayStatement := by
  intro F _ _ _ _ _ n _ r hr B hlen σ D hn
  have := generalLinear_t2Space F r
  have := generalLinear_locallyCompactSpace F r
  have := generalLinear_totallyDisconnectedSpace F r
  intro π hi hs b hb θ A hA hbound hzero hroot m hm t q f
  let z := kpPrefixUniformizerBlocks (F := F) B 1
  let x := coveredLeviBlockProjection B σ m
  let y (k : ℕ) := (z ^ n) ^ k * x
  let g (k : ℕ) := m.val*t.val^k
  let Δ (k : ℕ) : ℂ := kpWeylDiscriminantFactor (projection σ (g k))
  let S (k : ℕ) := Δ k * θ (g k)
  have hp (k : ℕ) : projection σ (g k) = B.leviEmbedding F (y k) := by
    have he : m * t^k = t^k * m := Subgroup.mem_center_iff.mp
      (Subgroup.pow_mem _ (kpLeviPrefixUniformizerPower_mem_center σ B 1) k) m
    change projection σ (m * t^k).val = _
    rw [he, ← leviEmbedding_coveredLeviBlockProjection, map_mul, map_pow]
    unfold t
    rw [coveredLeviBlockProjection_kpLeviPrefixUniformizerPower]
  have hx : B.leviEmbedding F x ∈ compactSlopeSet r (1 : Fˣ) 1 := by
    rwa [show B.leviEmbedding F x = projection σ m.val from leviEmbedding_coveredLeviBlockProjection B σ m]
  have hgeo (k : ℕ) (hk : 0 < k) :
      (IsRegularSemisimple (projection σ (g k)) ↔ ∀ i, IsRegularSemisimple (x i)) ∧
      ((∀ i, IsRegularSemisimple (x i)) → Δ k *
        ((LocalFieldData.ofInstances F).leviHalfModulus B (y k) : ℂ) = kpBlockDiscriminantFactor B x) := by
    obtain ⟨a,ha,he⟩ := strict_prefix (F := F) B hlen (n*k) (Nat.mul_pos (NeZero.pos n) hk)
    rw [pow_mul] at he
    have h := kpUnitBlockGeometry F r B x hx a ha
    dsimp only at h
    rw [he] at h
    unfold Δ
    rw [hp]
    exact h
  by_cases hreg : ∀ i, IsRegularSemisimple (x i)
  case neg =>
    have hz (k : ℕ) (hk : 0 < k) : f k = 0 := by
      unfold f
      rw [hzero (g k) (mt (hgeo k hk).1.mp hreg),mul_zero]
    refine ⟨fun k hk => ?_, tendsto_const_nhds.congr' ?_⟩
    · rw [hz k hk,norm_zero]; positivity
    · filter_upwards [eventually_gt_atTop 0] with k hk using (hz k hk).symm
  have hS : Tendsto S atTop (𝓝 0) := by
    apply kpRootTraceDecay F n r hr B hlen π hi hs b hb x hreg
    intro k hk
    dsimp only at hk ⊢
    rw [← show projection σ (g k) = B.leviEmbedding F ((kpPrefixUniformizerBlocks (F := F) B 1 ^ n) ^ k * x) from hp k] at hk ⊢
    exact hroot (g k) hk
  let χ := kpBlockJacquetCharacter B σ D hn
  have hΔ (k : ℕ) (hk : 0 < k) : Δ k = kpBlockDiscriminantFactor B x * (χ m : ℂ) * q^k := by
    have he := jacquet_modulus B σ D hn (m*t^k) (y k) (hp k)
    change (χ (m*t^k) : ℂ) = _ at he
    rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] at he
    rw [mul_assoc, show q = (χ t : ℂ) from rfl, he, ← (hgeo k hk).2 hreg,
      mul_assoc, Units.mul_inv, mul_one]
  have hne : Δ 1 ≠ 0 := Complex.ofReal_ne_zero.mpr
    (kpWeylDiscriminantFactor_pos ((hgeo 1 one_pos).1.mpr hreg)).ne'
  have he (k : ℕ) (hk : 0 < k) : f k = (q * (Δ 1)⁻¹) * S k := by
    change q^k * θ (g k) = _ * (Δ k * θ (g k))
    rw [← mul_assoc]
    congr 1
    apply mul_right_cancel₀ hne
    calc
      _ = q * Δ k := by rw [hΔ 1 one_pos, hΔ k hk, pow_one]; ring
      _ = _ := by field_simp
  have h1 : g 1 = m.val*t.val := by simp [g]
  rw [← h1]
  refine ⟨fun k hk => ?_, ?_⟩
  · have hb' : ‖S k‖ ≤ A := by
      unfold S Δ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
        (kpWeylDiscriminantFactor_pos ((hgeo k hk).1.mpr hreg)), mul_comm]
      exact hbound _ ((hgeo k hk).1.mpr hreg)
    rw [he k hk, norm_mul, norm_mul, mul_right_comm ‖q‖ A]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  · simpa using (hS.const_mul (q * (Δ 1)⁻¹)).congr'
      ((eventually_gt_atTop 0).mono fun k hk => (he k hk).symm)

end Langlands.KazhdanPatterson
