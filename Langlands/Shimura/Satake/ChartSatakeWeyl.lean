import Langlands.Shimura.Satake.ChartLangWeylModulus
import Langlands.Shimura.Satake.ChartRegularRepresentative
import Langlands.Shimura.Satake.ChartSatakeWeylStatement
import Langlands.Shimura.Satake.ChartUnipotentLangHaar
import Langlands.Shimura.Satake.IwasawaOrbitalCount

/-! # Weyl comparison by discrete orbital supports -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

open SatakeAlgebra

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "F" => p.adicCompletion ℚ
local instance satakeWeylValuativeRel : ValuativeRel F :=
  Langlands.Global.FiniteCompletion.valuativeRel p
local instance satakeWeylLocalField : IsNonarchimedeanLocalField F :=
  Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField p

variable (c : UnramifiedChart σ p n)

omit [IsScalarTower E K A] in
private theorem chartBlocksModulus_ne_zero
    (D : ∀ d : Fin n, chartSkewHeight c d ≃ₗ[F] chartSkewHeight c d) :
    chartBlocksModulus c D ≠ 0 := by
  unfold chartBlocksModulus
  exact Finset.prod_ne_zero_iff.mpr fun d _ =>
    (distribHaarChar_pos (A := F) (g := LinearEquiv.det (D d))).ne'

private theorem complex_count_eq (d : ℝ≥0) (hd : d ≠ 0) {N M : ℕ}
    (h : (N : ℝ≥0∞) = (d : ℝ≥0∞)⁻¹ * M) :
    (M : ℂ) = ((d : ℝ) : ℂ) * N := by
  have h' := congrArg (fun x : ℝ≥0∞ => (d : ℝ≥0∞) * x) h
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hd) ENNReal.coe_ne_top, one_mul] at h'
  have hr := congrArg ENNReal.toReal h'
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
  exact_mod_cast hr.symm

/-- Orbital supports at the two regular representatives have equal counts.
Their Satake coefficients therefore differ by the ratio of their Lang moduli. -/
theorem chartSatakeWeyl (hp : IsUnramifiedAt p K) (hn : 0 < n) :
    ChartSatakeWeylStatement c hp hn := by
  intro g hfin s m
  dsimp only
  let ν := chartValuation c hp hn
  let a := doubleCosetElement ℂ c.level g hfin
  change (ν.satake ℂ a).coeff (s • m) = _ * (ν.satake ℂ a).coeff m
  obtain ⟨t, t', x, hν, hν', hconj, ht, ht', hx, hval⟩ :=
    chartRegularRepresentative c hp hn m s
  obtain ⟨D, D', hD, hD', hratio⟩ := chartLangWeylModulus c hp m s t t' x ht ht' hx hval
  let U := chartUnipotent c
  have := chartPoints_isTopologicalGroup c
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  obtain ⟨_, _, hOpen, hCompact, hZero⟩ := chartUnipotentStatement c hp hn
  obtain ⟨μ, hHaar, hμ⟩ := chartUnipotentLangHaar c
  obtain ⟨e, he, hMap⟩ := hμ t D hD
  obtain ⟨e', he', hMap'⟩ := hμ t' D' hD'
  have count (z : c.torus) (B : ∀ d : Fin n, chartSkewHeight c d ≃ₗ[F] chartSkewHeight c d)
      (f : U ≃ₜ U) (hf : ∀ u, z.1 * (f u).1 = (u⁻¹ : U).1 * z.1 * u.1)
      (hmap : Measure.map f μ = (chartBlocksModulus c B)⁻¹ • μ) :
      (ν.satake ℂ a).coeff (ν z.1) =
        ((chartBlocksModulus c B : ℝ≥0) : ℂ) * (ν.orbitalSupport a z.1).ncard := by
    have hmap' : Measure.map f μ = ((chartBlocksModulus c B : ℝ≥0∞)⁻¹) • μ := by
      rw [hmap, ← ENNReal.coe_inv]
      · rfl
      · exact chartBlocksModulus_ne_zero c B
    obtain ⟨_, hc⟩ := iwasawaOrbitalCount (ν := ν) (Ω := ℂ) U μ hZero hOpen hCompact hHaar
      z.1 (c.torus_le_borel z.2) f hf _ hmap' a
    rw [← ν.satakeSupport_doubleCosetElement_ncard g hfin]
    exact complex_count_eq _ (chartBlocksModulus_ne_zero c B) hc
  let T := c.torus.subtype.comp c.cocharHom
  let P : localCocharacters E K p n ≃ localCocharacters E K p n := MulAction.toPerm s
  have hnorm (l : localCocharacters E K p n) :
      weylPoint c s * T (Multiplicative.ofAdd l) =
        T (Multiplicative.ofAdd (P l)) * weylPoint c s := by
    change weylPoint c s * (c.cocharPoint l).1 = (c.cocharPoint (s • l)).1 * weylPoint c s
    rw [← weylPoint_conj_cocharPoint c s l]
    group
  obtain ⟨orb⟩ := iwasawaOrbitalConjugacy (Ω := ℂ) ν T
    (fun l => c.torus_le_borel (c.cocharPoint l).2)
    (chartValuation_cocharPoint c hp hn) (weylPoint c s) P hnorm t.1
    (fun l => congrArg Subtype.val (torus_mul_comm c (c.cocharPoint l) t)) a
  have hncard : (ν.orbitalSupport a t'.1).ncard = (ν.orbitalSupport a t.1).ncard := by
    rw [hconj, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr orb.symm
  have h := count t D e he hMap
  have h' := count t' D' e' he' hMap'
  rw [hν] at h
  rw [hν', hncard] at h'
  rw [h', h]
  have hratio' := congrArg Complex.ofReal hratio
  push_cast at hratio'
  rw [hratio', mul_assoc]
  congr 2
  rw [Units.val_zpow_eq_zpow_val]
  rfl

end Langlands.Shimura.KottwitzUnramified.Satake
