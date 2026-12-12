import Langlands.Covering.KazhdanPatterson.KPOddStarScalar
import Langlands.Covering.KazhdanPatterson.KPQuadraticHilbertPairing
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair

/-! # Scalar covariance of the corrected star lift in even degree -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open KTheory LocalClassField
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

/-- The change of the quadratic star sign under scalar multiplication in
Kazhdan–Patterson (1986), Theorem 2.1 (ii). -/
def KPStarSignScalarLaw {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NeZero (2 : F)] {r : ℕ}
    (a : Fˣ) (g : GeneralLinear r F) : Prop :=
  kpStarSign (scalar a * g) = kpStarSign g *
    hilbertSymbol F a ((-1) ^ Fintype.card (KPIndexPair r) * determinant g ^ ((r : ℤ) - 1))

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)] {r n : ℕ}

private theorem kpHilbertPairing_pow_choose [NeZero n] (he : Even n)
    (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (a b : Fˣ) :
    H a b ^ n.choose 2 = kpSignRootOfUnity he (hilbertSymbol F a b) := by
  have hChoose : n.choose 2 = n / 2 * (n - 1) := by
    obtain ⟨k, hk⟩ := he
    rw [show n = 2 * k by omega, Nat.choose_two_right,
      show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring]
    simp only [Nat.mul_div_cancel_left _ two_pos]
  have hn : n ≠ 0 := NeZero.ne n
  have hPred : n - 1 = 2 * (n / 2 - 1) + 1 := by
    obtain ⟨k, hk⟩ := he
    omega
  rw [hChoose, pow_mul, kpHilbertPairing_pow_half he hζ H hH]
  change kpSignRootOfUnity he (hilbertSymbol F a b) ^ (n - 1) = _
  rw [hPred, pow_succ, pow_mul, ← map_pow, Int.units_sq, map_one, one_pow, one_mul]

/-- The quadratic star sign law supplies scalar covariance of the corrected even-degree
star lift. The scalar torus power and the scalar commutator give its two sign factors. -/
theorem kpTwistedStarMap_scalar_mul_of_even [NeZero n] (hn : (n : F) ≠ 0) (he : Even n)
    (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ u : rootsOfUnity n F, u ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hskew : ∀ u v, H v u = (H u v)⁻¹)
    (hσ : ∀ t u : Fin r → Fˣ, (κ.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (a : Fˣ) (g : GeneralLinear r F) (hs : KPStarSignScalarLaw a g) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    kpTwistedStarMap hn κ H c (scalar a * g) =
      scalarPowerLift σ n a * kpTwistedStarMap hn κ H c g := by
  classical
  let σ := κ.pointwiseMul (determinantTwist H c)
  let x := sectionMap σ (scalar a)
  let y := sectionMap σ g
  let S : ℤˣ →* rootsOfUnity n F := kpSignRootOfUnity he
  let m := Fintype.card (KPIndexPair r)
  let b := S (hilbertSymbol F a ((-1) ^ m))
  let d := S (hilbertSymbol F a (determinant g ^ ((r : ℤ) - 1)))
  let δ := determinant (scalar a : GeneralLinear r F)
  let z := H δ δ ^ (c * (n.choose 2 : ℤ))
  let B (g' : GeneralLinear r F) := kpDeterminantStarCorrection H c g' * S (kpStarSign g')
  have hcentral (u : rootsOfUnity n F) (w : σ.Extension) :
      w * inl σ u = inl σ u * w :=
    Subgroup.mem_center_iff.mp (σ.inl_mem_center u) w
  have hpair (u v : Fˣ) : H (u * v) (u * v) = H u u * H v v := by
    simp only [map_mul, MonoidHom.mul_apply]
    rw [hskew u v]
    group
  have hcorr : kpDeterminantStarCorrection H c (scalar a * g) =
      z⁻¹ * kpDeterminantStarCorrection H c g := by
    unfold kpDeterminantStarCorrection z
    rw [map_mul, hpair, mul_zpow, ← Nat.choose_two_right, zpow_neg]
  have hB : B (scalar a * g) = (B g * z⁻¹ * b) * d := by
    unfold B b d
    rw [hcorr, hs, map_mul, map_mul, map_mul]
    ac_rfl
  have hstar (g' : GeneralLinear r F) :
      kpTwistedStarMap hn κ H c g' = inl σ (B g') * kpNthPowerLift σ n g' := by
    unfold kpTwistedStarMap kpStarMap
    rw [dite_eq_left he]
    simp only [B, S, map_mul, mul_assoc]
    rfl
  have hTorus : torusPairing H c (fun _ : Fin r => a) (fun _ => a) ^ n.choose 2 = b * z := by
    have hprod :
        (∏ ij ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2),
          H a a) = H a a ^ m := by
      rw [← Finset.prod_subtype_eq_prod_filter (fun _ => H a a), Finset.subtype_univ,
        Finset.prod_const, Finset.card_univ]
    have hfirst : (H a a ^ m) ^ n.choose 2 = b := by
      rw [← (H a).map_pow, kpHilbertPairing_pow_choose he hζ H hH]
      change S (hilbertSymbol F a (a ^ m)) = S (hilbertSymbol F a ((-1) ^ m))
      rw [(hilbertSymbol F a).map_pow, (hilbertSymbol F a).map_pow, hilbertSymbol_self]
    rw [torusPairing_apply, hprod, mul_pow, hfirst]
    change b * ((H (diagonalDeterminant (fun _ : Fin r => a))
      (diagonalDeterminant (fun _ : Fin r => a)) ^ c) ^ n.choose 2) = b * z
    rw [← determinant_diagonalUnits, diagonalUnits_const_eq_scalar, ← zpow_natCast, ← zpow_mul]
  have hscalar : x ^ n = inl σ (b * z) * scalarPowerLift σ n a := by
    change (sectionMap σ (scalar a)) ^ n = _
    rw [← diagonalUnits_const_eq_scalar (r := r) a, sectionMap_diagonalUnits_pow σ H c hσ,
      hTorus]
    exact congrArg (fun u => inl σ (b * z) * sectionMap σ u)
      (diagonalUnits_const_eq_scalar (a ^ n))
  have hcomm := commutator_scalar_lift H c σ hσ hskew n hn hA a x y rfl
  have hcommPow : ⁅x, y⁆ ^ n.choose 2 = inl σ d := by
    rw [hcomm, ← map_pow]
    congr 1
    change (H a (determinant g) ^ ((r : ℤ) * (2 * c + 1) - 1)) ^ n.choose 2 = d
    rw [← (H a).map_zpow, kpHilbertPairing_pow_choose he hζ H hH]
    change S (hilbertSymbol F a (determinant g ^ ((r : ℤ) * (2 * c + 1) - 1))) =
      S (hilbertSymbol F a (determinant g ^ ((r : ℤ) - 1)))
    congr 1
    rw [map_zpow, map_zpow,
      show (r : ℤ) * (2 * c + 1) - 1 = 2 * ((r : ℤ) * c) + ((r : ℤ) - 1) by ring,
      zpow_add, zpow_mul (hilbertSymbol F a (determinant g)), zpow_ofNat,
      Int.units_sq, one_zpow, one_mul]
  have hxy := mul_pow_mul_commutatorElement_pow_choose (hcomm ▸ σ.inl_mem_center _) n
  rw [hcommPow, hscalar] at hxy
  have hproj : projection σ (x * y) = scalar a * g := by
    simp only [x, y, map_mul, projection_sectionMap]
  have hcancel : (B g * z⁻¹ * b) * (b * z) = B g := by
    have hb : b * b = 1 := by
      unfold b
      rw [← map_mul, hilbertSymbol_mul_self, map_one]
    calc
      _ = B g * ((z⁻¹ * z) * (b * b)) := by ac_rfl
      _ = _ := by rw [hb, inv_mul_cancel, mul_one, mul_one]
  change _ = scalarPowerLift σ n a * _
  rw [hstar, hstar, hB, ← hproj, ← pow_eq_kpNthPowerLift σ hA]
  calc
    _ = inl σ (B g * z⁻¹ * b) * ((x * y) ^ n * inl σ d) := by
      rw [map_mul, mul_assoc, hcentral d ((x * y) ^ n)]
    _ = inl σ (B g) * (scalarPowerLift σ n a * y ^ n) := by
      rw [hxy, ← mul_assoc, ← mul_assoc, ← map_mul, hcancel]
      exact mul_assoc _ _ _
    _ = _ := by
      rw [← mul_assoc, ← hcentral (B g), mul_assoc]
      rfl

/-- The unit orbital identity descends through a scalar multiple in even degree under
the quadratic sign law and the matching of central characters. -/
theorem kpHeckeIntegralIdentity_unit_of_scalar_mul_of_even [NeZero n]
    (hn : (n : F) ≠ 0) (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ u : rootsOfUnity n F, u ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hskew : ∀ u v, H v u = (H u v)⁻¹)
    (hσ : ∀ t u : Fin r → Fˣ, (κ.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (a : Fˣ) (g : GeneralLinear r F) (hs : KPStarSignScalarLaw a g) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    let z : Subgroup.center σ.Extension :=
      ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩
    ∀ (K : Subgroup (GeneralLinear r F)) (Kt : Subgroup σ.Extension)
      (φ : GeneralLinear r F → ℂ) (φt : σ.Extension → ℂ)
      (χ : Fˣ →* ℂˣ) (χt : Subgroup.center σ.Extension →* ℂˣ),
    χt z = χ a →
    IsSphericalCosetFunction K scalar χ 1 1 φ →
    IsSphericalCosetFunction Kt (Subgroup.center σ.Extension).subtype χt 1 1 φt →
    KPHeckeIntegralIdentity σ φ φt (scalar a * g) (kpTwistedStarMap hn κ H c (scalar a * g)) →
    KPHeckeIntegralIdentity σ φ φt g (kpTwistedStarMap hn κ H c g) := by
  intro σ z K Kt φ φt χ χt hχ hφ hφt h
  exact kpHeckeIntegralIdentity_of_scalar_mul hn κ H c hA a g φ φt χ χt hχ
    (hφ.center_mul (fun u => (scalarToCenter u).property) a)
    (hφt.center_mul Subtype.property z)
    (kpTwistedStarMap_scalar_mul_of_even hn he hζ κ H c hA hH hskew hσ a g hs) h

end Langlands.KazhdanPatterson
