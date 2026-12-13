import Langlands.Covering.KazhdanPatterson.KPStarBlockCompatibilityStatement
import Langlands.Covering.KazhdanPatterson.KPStarBlockSign
import Langlands.Covering.KazhdanPatterson.KPQuadraticHilbertPairing
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly

/-! # Block compatibility of the corrected star map -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open JacquetLanglands (IsRegularSemisimple)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open LocalClassField KTheory

attribute [local instance] trivialCoefficientAction

namespace BlockStar

section Powers

variable {G D A : Type} [Group G] [Group D] [CommGroup A]

private def coeff (σ : CentralTwoCocycle G A) (g : G) (n : ℕ) : A :=
  ∏ j ∈ Finset.range n, σ (g ^ j, g)

private theorem lift_coords (σ : CentralTwoCocycle G A) (g : G) (n : ℕ) :
    kpNthPowerLift σ n g = ⟨coeff σ g n, g ^ n⟩ := by
  unfold kpNthPowerLift coeff
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, Finset.prod_range_succ, pow_succ]
    apply NormalizedTwoCocycle.Extension.ext <;> simp

private theorem coeff_map (σ : CentralTwoCocycle G A) (τ : CentralTwoCocycle D A)
    (φ : G →* D) (m : NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) φ)
    {n : ℕ} (hA : ∀ a : A, a ^ n = 1) (g : G) :
    coeff τ (φ g) n = coeff σ g n * m.cochain (g ^ n) := by
  have h : m.toMonoidHom (kpNthPowerLift σ n g) = kpNthPowerLift τ n (φ g) := by
    rw [kpNthPowerLift, map_pow, pow_eq_kpNthPowerLift τ hA]
    rfl
  rw [lift_coords, lift_coords] at h
  exact congrArg NormalizedTwoCocycle.Extension.left h.symm

private theorem coeff_mul (σ τ : CentralTwoCocycle G A) (g : G) (n : ℕ) (u : A)
    (h : ∀ j : ℕ, τ (g ^ j, g) = σ (g ^ j, g) * u ^ j) :
    coeff τ g n = coeff σ g n * u ^ n.choose 2 := by
  unfold coeff
  simp only [h, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right]

end Powers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

private def sign (n : ℕ) (g : GeneralLinear r F) : rootsOfUnity n F :=
  if he : Even n then kpSignRootOfUnity he (kpStarSign g) else 1

private theorem star_left (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (g : GeneralLinear r F) :
    (kpTwistedStarMap hn K H c g).left = kpDeterminantStarCorrection H c g *
      (sign n g * coeff (K.pointwiseMul (determinantTwist H c)) g n) := by
  rw [kpTwistedStarMap, kpStarMap, sign]
  split <;> simp [lift_coords]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem correction (g : GeneralLinear r F) :
    kpDeterminantStarCorrection H c g = ((H (determinant g) (determinant g) ^ c) ^ n.choose 2)⁻¹ := by
  rw [kpDeterminantStarCorrection, Nat.choose_two_right, zpow_neg, zpow_mul, zpow_natCast]

private theorem star_block_left (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (g : GeneralLinear r F) :
    (kpTwistedStarMap hn K H c g).left = sign n g * coeff K g n := by
  rw [star_left H c hn K g, coeff_mul K _ g n (H (determinant g) (determinant g) ^ c) ?_,
    correction, ← mul_assoc (sign n g), mul_comm _ ((H _ _ ^ c) ^ _), inv_mul_cancel_left]
  intro j
  rw [CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, map_pow, map_pow,
    MonoidHom.pow_apply]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (j : ℤ)]

variable (B : BlockShape r)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem coeff_levi (z : B.Levi F) :
    coeff (blockLeviCocycle B κ H c) z n = (∏ i, coeff (κ i) (z i) n) *
      ((∏ p : KPIndexPair B.length, H (determinant (z p.1.1)) (determinant (z p.1.2)) ^ n.choose 2) *
      (H (determinant (B.leviEmbedding F z)) (determinant (B.leviEmbedding F z)) ^ c) ^ n.choose 2) := by
  have hi : coeff (blockInternalCocycle B κ) z n = ∏ i, coeff (κ i) (z i) n := by
    simp only [coeff, blockInternalCocycle_apply, Pi.pow_apply]
    rw [Finset.prod_comm]
  rw [coeff_mul (blockInternalCocycle B κ) _ z n
    (torusPairing H c (blockDeterminants B z) (blockDeterminants B z)) ?_, hi,
    torusPairing_apply, mul_pow, ← Finset.prod_pow, determinant_leviEmbedding_eq_prod]
  · congr 2
    exact Finset.prod_subtype _ (by simp) _
  · intro j
    rw [blockLeviCocycle_apply, map_pow, map_pow, MonoidHom.pow_apply]

private theorem sign_levi [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (z : B.Levi F) (hreg : IsRegularSemisimple ((B.leviEmbedding F z) ^ n)) :
    sign n (B.leviEmbedding F z) *
      (∏ p : KPIndexPair B.length, H (determinant (z p.1.1)) (determinant (z p.1.2)) ^ n.choose 2) =
      ∏ i, sign n (z i) := by
  by_cases he : Even n
  · have hChoose : n.choose 2 = n / 2 * (n - 1) := by
      obtain ⟨m, hm⟩ := he
      rw [show n = 2 * m by omega, Nat.choose_two_right,
        show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring]
      simp only [Nat.mul_div_cancel_left _ two_pos]
    have hn0 : n ≠ 0 := NeZero.ne n
    have hPred : n - 1 = 2 * (n / 2 - 1) + 1 := by
      obtain ⟨m, hm⟩ := he
      omega
    have hw (a b : Fˣ) : H a b ^ n.choose 2 = kpSignRootOfUnity he (hilbertSymbol F a b) := by
      rw [hChoose, pow_mul, kpHilbertPairing_pow_half he hζ H hH]
      change kpSignRootOfUnity he _ ^ (n - 1) = _
      rw [hPred, pow_succ, pow_mul, ← map_pow, Int.units_sq, map_one, one_pow, one_mul]
    simp only [sign, dite_eq_left he, kpStarSign_leviEmbedding B z he hreg, hw,
      ← map_prod, ← map_mul, mul_assoc, ← pow_two, Int.units_sq, mul_one]
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hChoose : n.choose 2 = n * m := by
      rw [Nat.choose_two_right, show n - 1 = 2 * m by omega,
        show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_cancel_left _ two_pos]
    simp [sign, he, hChoose, pow_mul, hA]

private theorem collect {A : Type} [CommGroup A] (T s b w m : A) :
    T⁻¹ * (s * (b * (w * T) * m)) = s * w * b * m := by
  calc
    _ = T⁻¹ * (T * (s * w * b * m)) := by ac_rfl
    _ = _ := inv_mul_cancel_left _ _

private theorem ambient_left [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c)
      (K.pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (z : B.Levi F) (hreg : IsRegularSemisimple ((B.leviEmbedding F z) ^ n)) :
    (kpTwistedStarMap hn K H c (B.leviEmbedding F z)).left =
      (∏ i, (kpTwistedStarMap hn (κ i) H c (z i)).left) * m.cochain (z ^ n) := by
  rw [star_left, coeff_map _ _ _ m hA z, coeff_levi, correction]
  simp only [star_block_left, Finset.prod_mul_distrib]
  rw [← sign_levi H B hζ hA hH z hreg]
  exact collect _ _ _ _ _

end BlockStar

/-- Zou's block identity for the corrected star map, for every comparison fixing coefficients. -/
theorem kpStarBlockCompatibility : KPStarBlockCompatibilityStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G r B hB κ m z hreg y
  change kpTwistedStarMap hn (K r) H c (B.leviEmbedding F z) = ⟨(∏ i, (kpTwistedStarMap hn (κ i) H c (z i)).left) *
    m.cochain (fun i => (kpTwistedStarMap hn (κ i) H c (z i)).right),
    B.leviEmbedding F (fun i => (kpTwistedStarMap hn (κ i) H c (z i)).right)⟩
  have hy : (fun i => (kpTwistedStarMap hn (κ i) H c (z i)).right) = z ^ n := by
    funext i
    exact projection_kpTwistedStarMap hn (κ i) H c (z i)
  rw [hy]
  apply NormalizedTwoCocycle.Extension.ext
  · exact BlockStar.ambient_left H c B κ hζ hn hA hH (K r) m z hreg
  · rw [map_pow]
    exact projection_kpTwistedStarMap hn (K r) H c (B.leviEmbedding F z)

end Langlands.KazhdanPatterson
