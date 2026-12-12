import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof

/-! # Reduction of the unit orbital identity to integral matrices -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "O" => FML.ringOfIntegers F
local notation "K" => integralSubgroup (Fin r) O

/-- The unit orbital identity on the integral subgroup for the normalized integral
test functions. -/
def KPIntegralUnitIdentity (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (Dτ : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  let τ := κ.pointwiseMul (determinantTwist H c)
  ∀ g ∈ K, JacquetLanglands.IsRegularSemisimple (g ^ n) →
    KPHeckeIntegralIdentity τ kpIntegralUnitFunction (kpCoveredIntegralUnitFunction τ Dτ ε)
      g (kpTwistedStarMap hn κ H c g)

/-- For compatible central characters, the unit orbital identity on the regular-power
locus follows from the identity for the normalized integral test functions on `K`. -/
theorem kpHeckeIntegralIdentity_unit_of_integralUnitFunctions [CharZero F] [NeZero n]
    (hr : 0 < r) (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    let τ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, τ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ (Dτ : LocalSplitData (projection τ)), IsKPNormalizedIntegralSplitData τ Dτ hn →
    ∀ (ε : rootsOfUnity n F →* ℂˣ) (χ : Fˣ →* ℂˣ) (χt : Subgroup.center τ.Extension →* ℂˣ),
    (∀ a, χt ⟨inl τ a, τ.inl_mem_center a⟩ = ε a) →
    (∀ a, χt ⟨scalarPowerLift τ n a, scalarPowerLift_mem_center τ n hA a⟩ = χ a) →
    KPIntegralUnitIdentity hn κ H c Dτ ε →
    ∀ (φ : G → ℂ) (φt : τ.Extension → ℂ),
    IsSphericalCosetFunction K scalar χ 1 1 φ →
    IsSphericalCosetFunction Dτ.lift.range (Subgroup.center τ.Extension).subtype χt 1 1 φt →
    ∀ ξ : G, JacquetLanglands.IsRegularSemisimple (ξ ^ n) →
      KPHeckeIntegralIdentity τ φ φt ξ (kpTwistedStarMap hn κ H c ξ) := by
  intro τ hτ Dτ hDτ ε χ χt hε hχ hInt φ φt hφ hφt ξ hξ
  have hskew := hilbertNormResiduePairing_skew hζ hH
  have hrad := hilbertNormResiduePairing_radical hζ hH
  by_cases hs : HasIntegralScalarConjugate O ξ
  · obtain ⟨a, x, hx⟩ := hs
    suffices h : KPHeckeIntegralIdentity τ φ φt (scalar a * ξ)
        (kpTwistedStarMap hn κ H c (scalar a * ξ)) by
      rcases Nat.even_or_odd n with he | ho
      · exact kpHeckeIntegralIdentity_unit_of_scalar_mul_of_even hn he hζ κ H c hA hH hskew
          hτ a ξ (kpStarSignScalarLaw_of_regular_pow ξ he hξ a)
          K Dτ.lift.range φ φt χ χt (hχ a) hφ hφt h
      · exact kpHeckeIntegralIdentity_unit_of_scalar_mul_of_odd hn ho κ H c hA hτ a ξ
          K Dτ.lift.range φ φt χ χt (hχ a) hφ hφt h
    apply kpHeckeIntegralIdentity_of_conj hn κ H c x (scalar a * ξ) φ φt
    apply (kpHeckeIntegralIdentity_unit_iff_integralUnitFunctions τ Dτ ε hr hn hDτ
      hε hφ hφt hx (projection_kpTwistedStarMap hn κ H c _)).2
    apply hInt _ hx
    have hcomm : Commute (scalar a) ξ := Matrix.GeneralLinearGroup.scalar_commute a ξ
    have hpow : (scalar a * ξ) ^ n = scalar (a ^ n) * ξ ^ n := by
      rw [hcomm.mul_pow, map_pow]
    have hconjpow : (x⁻¹ * (scalar a * ξ) * x) ^ n = x⁻¹ * (scalar a * ξ) ^ n * x := by
      simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := scalar a * ξ) (i := n))
    rw [hconjpow, hpow]
    exact BaseChange.isRegularSemisimple_conj (BaseChange.isRegularSemisimple_scalar_mul hξ _) x
  · exact kpHeckeIntegralIdentity_unit_of_no_integralScalarConjugate τ Dτ hn hDτ H c hτ hskew
      hA hrad hφ hφt (projection_kpTwistedStarMap hn κ H c ξ) hs

end Langlands.KazhdanPatterson
