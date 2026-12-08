import Langlands.Shimura.Unitary.UnitaryBaseChangeLinearIwasawa
import Langlands.Shimura.Unitary.UnitaryChartValuation
import Langlands.Shimura.Satake.ChartTriangular
import Langlands.Shimura.Satake.ChartUnipotent

/-! # Iwasawa exponents for the unitary group

See `UnitaryBaseChangeUnitaryIwasawa.md`.
-/

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum
open scoped CategoryTheory.MonObj Valued WithZero

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Shimura.UnitaryFundamentalLemma

open CentralSimpleUnitaryData KottwitzUnramified KottwitzUnramified.Satake SatakeAlgebra
open Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality (FinitePlacesAbove)

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "vₚ" => rationalPrimePlace p
local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr vₚ)
local notation "G" => LocalPoints D.toSecondKindInvolution vₚ
local notation "M" => MatrixProduct K vₚ n
local notation "j" => D.unitaryLocalInclusion vₚ

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)

local notation "J" => unitaryLevel c
local notation "ν" => unitaryChartValuation c hp
local notation "Λ₀" => unitaryCocharacters E K vₚ n

private theorem unitaryChartValuation_zero_iff (g : U) :
    ν g = 0 ↔ ∃ u : U, IsUpperUnipotent (chartUnit c u) ∧ (u : U ⧸ J) = (g : U ⧸ J) := by
  let hn := Nat.zero_lt_of_lt D.rank_gt_one
  let νG := chartValuation c hp hn
  have he (x : U) : (j x : G ⧸ c.level) = (j g : G ⧸ c.level) ↔
      (x : U ⧸ J) = (g : U ⧸ J) := by
    simp only [QuotientGroup.eq, unitaryLevel, Subgroup.mem_comap, map_mul, map_inv]
  have hzero : ν g = 0 ↔ νG.coset (j g : G ⧸ c.level) = 0 := by
    rw [IwasawaValuation.coset_mk]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [hzero, (chartUnipotentStatement c hp hn).2.2.2.2 (j g : G ⧸ c.level)]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hB, hM, hD⟩ := (mem_chartUnipotent c u.1).mp u.2
    let x := D.unitaryLocalLift vₚ u.1 hM
    have hx : j x = u.1 := D.unitaryLocalInclusion_lift vₚ u.1 hM
    refine ⟨x, ⟨?_, ?_⟩, (he x).mp ?_⟩
    · change ∀ w i, (pointUnit c.charts (j x) : M) w i i = 1
      rwa [hx]
    · change IsUpper K vₚ n (pointUnit c.charts (j x) : M)
      rw [hx]
      exact hB
    · rwa [hx]
  · rintro ⟨x, hx, hq⟩
    exact ⟨⟨j x, (mem_chartUnipotent c (j x)).mpr ⟨hx.2, rfl, hx.1⟩⟩, (he x).mpr hq⟩

private theorem unitaryChartValuation_cocharPoint (m : Λ₀) :
    ν (unitaryCocharPoint c m.1 m.2).1 = m := by
  apply Subtype.ext
  let hn := Nat.zero_lt_of_lt D.rank_gt_one
  calc
    _ = chartValuation c hp hn (j (unitaryCocharPoint c m.1 m.2).1) := rfl
    _ = chartValuation c hp hn (c.cocharPoint m.1).1 :=
      congrArg (chartValuation c hp hn) (unitaryLocalInclusion_cocharPoint c m.1 m.2)
    _ = m.1 := chartValuation_cocharPoint c hp hn m.1

omit [IsScalarTower E K A] in
private theorem unitaryDiagonal_mem_borel {a : Exponents K n p} {t : U}
    (ht : IsDiagonalPower a (chartUnit c t)) : t ∈ unitaryBorel c :=
  fun w => ht w ▸ Matrix.blockTriangular_diagonal _

private theorem unitaryChartValuation_diagonalPower {a : Exponents K n p} {t : U}
    (ht : IsDiagonalPower a (chartUnit c t)) : (ν t).1.1.1 = a := by
  let : Module.Finite ℚ A := D.finite_rat
  let b : unitaryBorel c := ⟨t, unitaryDiagonal_mem_borel c ht⟩
  have hb : (ν b.1).1 = torusValAux c hp (c.torusProjection (unitaryBorelInclusion c b)) := by
    rw [unitaryChartValuation_borel, unitaryTorusInclusion_unitaryTorusProjection]
  funext w i
  have hval := val_diag_borel c hp (unitaryBorelInclusion c b) w i
  rw [← hb] at hval
  change Valued.v ((chartUnit c t : M) w i i) = WithZero.exp (-((ν t).1.1.1 w i)) at hval
  have hv := valued_primeUnit_zpow w (hp w) (a w i)
  simp only [Units.val_zpow_eq_zpow_val, primeUnit, Units.val_mk0,
    KottwitzDual.residuePrime_rationalPrimePlace'] at hv
  rw [ht w, Matrix.diagonal_apply_eq, hv] at hval
  exact neg_injective (WithZero.exp_injective hval).symm

/-- The unitary Iwasawa exponent is the matrix exponent of the unitary chart valuation. -/
def unitaryIwasawaExponents : UnitaryIwasawaExponents c where
  exponent q := ((ν).coset q).1.1.1
  exponent_spec q a := by
    constructor
    · induction q using QuotientGroup.induction_on with
      | H g =>
        intro ha
        let m := ν g
        let t := unitaryCocharPoint c m.1 m.2
        have htB := unitaryTorus_le_unitaryBorel c t.2
        have hz : ν (t.1⁻¹ * g) = 0 := by
          have he := (ν).map_mem_mul t.1 (t.1⁻¹ * g) htB
          rw [mul_inv_cancel_left, unitaryChartValuation_cocharPoint c hp m] at he
          exact add_left_cancel (he.symm.trans (add_zero m).symm)
        obtain ⟨u, hu, hq⟩ := (unitaryChartValuation_zero_iff c hp _).mp hz
        refine ⟨t.1, u, ?_, hu, ?_⟩
        · change m.1.1.1 = a at ha
          rw [← ha]
          change IsDiagonalPower m.1.1.1 (pointUnit c.charts (j t.1))
          rw [show j t.1 = (c.cocharPoint m.1).1 from
            unitaryLocalInclusion_cocharPoint c m.1 m.2]
          rw [c.pointUnit_cocharPoint]
          exact isDiagonalPower_cocharMatrixUnit m.1.1.1
        · have h := congrArg (fun q : U ⧸ J => t.1 • q) hq
          simp only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left] at h
          exact h.symm
    · rintro ⟨t, u, ht, hu, rfl⟩
      have hu₀ : ν u = 0 := (unitaryChartValuation_zero_iff c hp u).mpr ⟨u, hu, rfl⟩
      rw [IwasawaValuation.coset_mk, (ν).map_mem_mul _ _ (unitaryDiagonal_mem_borel c ht),
        hu₀, add_zero]
      exact unitaryChartValuation_diagonalPower c hp ht

end Langlands.Shimura.UnitaryFundamentalLemma
