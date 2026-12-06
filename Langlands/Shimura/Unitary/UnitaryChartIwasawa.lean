import Langlands.Shimura.Unitary.UnitaryChartIwasawaStatement
import Langlands.Shimura.Unitary.SimilitudeLocalScalarUnitary
import Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenProof
import Langlands.Shimura.Satake.ChartValuation

/-! # Compact open level and Iwasawa decomposition for the local unitary group

The level topology is inherited by closed embedding. For Iwasawa decomposition,
the multiplier of the torus part of an upper triangular point can be removed
by an integral diagonal point when that multiplier has valuation one.
See `UnitaryChartIwasawa.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField Valued WithZero CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality

variable {E K A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)}
  (c : UnramifiedChart σ p n)

local notation "ν" => AlgebraInvolution.Points.multiplier σ.rationalInvolution (p.adicCompletion ℚ)

/-- The multiplier of a chart level point has valuation one. -/
theorem level_multiplier_valuation (hn : 0 < n) {k : LocalPoints σ p} (hk : k ∈ c.level) :
    Valued.v (ν k : p.adicCompletion ℚ) = 1 := by
  have h (g : LocalPoints σ p) (hg : g ∈ c.level) : Valued.v (ν g : p.adicCompletion ℚ) ≤ 1 :=
    (mem_adicCompletionIntegers _ _ _).mp
      (multiplier_mem_integers σ c hn g ((c.mem_level g).mp hg).1)
  have hi := h k⁻¹ (inv_mem hk)
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at hi
  exact le_antisymm (h k hk) ((inv_le_one₀ (pos_iff_ne_zero.mpr
    ((Valuation.ne_zero_iff _).mpr (ν k).ne_zero))).mp hi)

/-- The multiplier exponent of the torus valuation is zero on points with unit multiplier. -/
theorem torusValAux_multiplier_eq_zero (hp : IsUnramifiedAt p K) (hn : 0 < n) (t : c.torus)
    (ht : Valued.v (ν t.1 : p.adicCompletion ℚ) = 1) : (torusValAux c hp t).1.2 = 0 := by
  let m := torusValAux c hp t
  obtain ⟨u, hu, htu⟩ := torusValAux_spec c hp t
  have htμ : ν t.1 = (rationalPrimeUnit p ^ m.1.2) * ν u.1 := by
    calc
      ν t.1 = ν (c.cocharHom (Multiplicative.ofAdd m) * u).1 := congrArg (fun x => ν x.1) htu
      _ = _ := by
        rw [Subgroup.coe_mul, map_mul]
        rfl
  rw [htμ, Units.val_mul, map_mul, level_multiplier_valuation c hn hu, mul_one,
    Units.val_zpow_eq_zpow_val, map_zpow₀, rationalPrimeUnit, Units.val_mk0,
    valued_residuePrime, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one] at ht
  exact neg_eq_zero.mp (WithZero.exp_injective (ht.trans WithZero.exp_zero.symm))

end Langlands.Shimura.KottwitzUnramified.Satake

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : Langlands.Global.FinitePlace ℚ}
  (c : UnramifiedChart D.toSecondKindInvolution p n)

local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)
local notation "ν" => AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ)

omit [IsScalarTower E K A] in
/-- The unitary chart level is open in the local unitary group. -/
theorem unitaryLevel_isOpen : IsOpen (unitaryLevel c : Set U) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact ((chartLevelCompactOpen D.toSecondKindInvolution n
    (Nat.zero_lt_of_lt D.rank_gt_one) p c).1).preimage
    (D.unitaryLocalInclusion_isClosedEmbedding p).continuous

omit [IsScalarTower E K A] in
/-- The unitary chart level is compact in the local unitary group. -/
theorem unitaryLevel_isCompact : IsCompact (unitaryLevel c : Set U) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (D.unitaryLocalInclusion_isClosedEmbedding p).isCompact_preimage
    (chartLevelCompactOpen D.toSecondKindInvolution n (Nat.zero_lt_of_lt D.rank_gt_one) p c).2

private theorem unitary_exists_mul_mem_borel_of_tower (hp : IsUnramifiedAt p K) (g : U) :
    ∃ k ∈ unitaryLevel c, g * k ∈ unitaryBorel c := by
  have hn := Nat.zero_lt_of_lt D.rank_gt_one
  let j := D.unitaryLocalInclusion p
  obtain ⟨k, hk, hgk⟩ := exists_mul_mem_borel c (j g)
  let b : c.borel := ⟨j g * k, hgk⟩
  let t := c.torusProjection b
  have htμ : ν t.1 = ν k := by
    change ν (D.unitaryLocalInclusion p g * k) = ν k
    rw [map_mul, D.unitaryLocalInclusion_multiplier, one_mul]
  have htval : Valued.v (ν t.1 : p.adicCompletion ℚ) = 1 := by
    rw [htμ, level_multiplier_valuation c hn hk]
  have hm := torusValAux_multiplier_eq_zero c hp hn t htval
  obtain ⟨u, hu, htu⟩ := torusValAux_spec c hp t
  have huμ : ν u.1 = ν k := by
    rw [← htμ]
    conv_rhs => rw [htu]
    rw [Subgroup.coe_mul, map_mul]
    change ν u.1 = (rationalPrimeUnit p ^ (torusValAux c hp t).1.2) * ν u.1
    rw [hm, zpow_zero, one_mul]
  have hku : ν (k * u.1⁻¹) = 1 := by
    rw [map_mul, map_inv, huμ, mul_inv_cancel]
  refine ⟨D.unitaryLocalLift p (k * u.1⁻¹) hku, ?_, ?_⟩
  · rw [mem_unitaryLevel, unitaryLocalInclusion_lift]
    exact mul_mem hk (inv_mem hu)
  · rw [mem_unitaryBorel, map_mul, unitaryLocalInclusion_lift, ← mul_assoc]
    exact mul_mem hgk (c.torus_le_borel (inv_mem u.2))

omit [IsScalarTower E K A] in
/-- Every local unitary point becomes upper triangular after right multiplication by an
element of the unitary chart level. -/
theorem unitary_exists_mul_mem_borel (hp : IsUnramifiedAt p K) (g : U) :
    ∃ k ∈ unitaryLevel c, g * k ∈ unitaryBorel c := by
  let σ₀ : A → A := D.involution
  have hadd := D.involution.apply_add
  have hone := D.involution.apply_one
  have hmul := D.involution.apply_mul
  have hinv := D.involution.involutive
  have hcenter := D.onCenter
  have hrank := D.rank_gt_one
  have hcentral := D.central
  have hsimple := D.simple
  have hfinite := D.finite
  have hdim := D.dimension
  let φ := c.charts
  let cc := c.conj
  have hcc := c.conj_integer
  have hφ := c.involution_eq
  -- The action through K gives a scalar tower for the same rational involution.
  let : Algebra E A := ((algebraMap K A).comp (algebraMap E K)).toAlgebra'
    (fun r a => Algebra.commutes (algebraMap E K r) a)
  have : IsScalarTower E K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ E A := IsScalarTower.of_algebraMap_eq fun r =>
    (IsScalarTower.algebraMap_apply ℚ K A r).trans
      (congrArg (algebraMap K A) (IsScalarTower.algebraMap_apply ℚ E K r))
  let D' : CentralSimpleUnitaryData E K A n :=
    { involution :=
        { linear :=
            { toFun := σ₀
              map_add' := hadd
              map_smul' := fun r a => by
                change σ₀ (algebraMap K A (algebraMap E K r) * a) =
                  algebraMap K A (algebraMap E K r) * σ₀ a
                have hfix : σ₀ (algebraMap K A (algebraMap E K r)) =
                    algebraMap K A (algebraMap E K r) :=
                  (hcenter (algebraMap E K r)).trans
                    (congrArg (algebraMap K A) ((cmConjugation E K).commutes r))
                exact (hmul _ _).trans ((congrArg (fun x => σ₀ a * x) hfix).trans
                  (Algebra.commutes (algebraMap E K r) (σ₀ a)).symm) }
          map_one := hone
          map_mul := hmul
          involutive := hinv }
      onCenter := hcenter
      rank_gt_one := hrank
      central := hcentral
      simple := hsimple
      finite := hfinite
      dimension := hdim }
  let c' : UnramifiedChart D'.toSecondKindInvolution p n :=
    ⟨φ, cc, hcc, hφ⟩
  exact unitary_exists_mul_mem_borel_of_tower c' hp g

omit [IsScalarTower E K A] in
/-- Compactness, openness and Iwasawa decomposition of the unitary chart. -/
theorem unitaryChartIwasawa : UnitaryChartIwasawaStatement c :=
  ⟨unitaryLevel_isOpen c, unitaryLevel_isCompact c, unitary_exists_mul_mem_borel c⟩

end Langlands.Shimura.CentralSimpleUnitaryData
