import Langlands.Covering.KazhdanPatterson.KPMatchedTraceProduct
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameDegree
import Langlands.Covering.KazhdanPatterson.KPAdelicComparisonReduction

/-! # The product formula with arbitrary centre degree -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global Global.AdelicSiegelFactors BaseChange JacquetLanglands IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open scoped NNReal
variable {r n : ℕ} [NeZero n] {c : ℤ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open scoped KPTracePlace
open GeneralLinear GeneralLinear.Iwasawa KTheory

theorem KPTracePlace.factor_degree (p : KPTracePlace r n c) :
    let d := kpCenterDegree (r+1) n c
    let A := LocalField.residueNormalizedAbsoluteValue p.F
    p.factor * ((d : ℂ) / (A (d : p.F) : ℂ)) =
      (Real.sqrt (A (n : p.F)) : ℂ) ^ (r+1) / (Real.sqrt (A (d : p.F)) : ℂ) := by
  intro d A
  have hd : 0 < d := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast NeZero.ne n)
  have hn : 0 < A (n : p.F) := A.pos p.hn
  have hd' : 0 < A (d : p.F) := A.pos (by exact_mod_cast hd.ne')
  have he : kpCharacterLiftConstant p.F (r+1) n c =
      (d : ℝ) * (Real.sqrt (A (d : p.F)))⁻¹ * Real.sqrt (A (n : p.F)) ^ (r+1) := by
    rw [kpCharacterLiftConstant,kpLocalDegreeFactor,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast hn.le,← Real.rpow_neg hd'.le,
      show (1 / 2 : ℝ) * ((r+1 : ℕ) : ℝ) = ((r+1 : ℕ) : ℝ) / 2 by ring]
  have hD : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hN : (Real.sqrt (A (n : p.F)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  have hD' : (Real.sqrt (A (d : p.F)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd').ne'
  have sq (x : ℝ) (hx : 0 < x) : (x : ℂ) = (Real.sqrt x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hx.le]
  rw [factor,he,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_inv,Complex.ofReal_pow,sq _ hn,sq _ hd',pow_right_comm, pow_two]
  field_simp

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
set_option quotPrecheck false
local notation "Fv" => fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
local notation "I" => InfinitePlace K

theorem kpTrace_sqrt_product (V : Finset (FinitePlace K))
    (hv : ∀ w ∉ V, HeightOneSpectrum.adicAbv K w (n : K) = 1) {m : ℕ} (hm : m ∣ n) :
    (∏ _w : I, (m : ℂ)) * ∏ v : V, (Real.sqrt
      (LocalField.residueNormalizedAbsoluteValue (Fv v.val) (m : Fv v.val)) : ℂ) = 1 := by
  have hm' := Nat.pos_of_dvd_of_pos hm (NeZero.pos n)
  have hp := prod_norm_diagonal_eq_one K (show (m : K) ≠ 0 by exact_mod_cast hm'.ne')
  have hs : Function.mulSupport (fun v => ‖finiteProjection K v (diagonal K (m : K))‖) ⊆ V := by
    intro v hmem
    by_contra hn
    apply hmem
    dsimp only
    rw [← kpFinitePlace_residueAbs_natCast]
    let A := LocalField.residueNormalizedAbsoluteValue (Fv v)
    have hle (k : ℕ) : A (k : Fv v) ≤ 1 :=
      residueNormalizedAbsoluteValue_le_one_of_mem_integer (natCast_mem _ k)
    refine le_antisymm (hle _) ?_
    obtain ⟨k,hk⟩ := hm
    calc
      1 = A (n : Fv v) := (kpFinitePlace_residueNormalizedAbsoluteValue_natCast (n := n) v (hv v hn)).symm
      _ = A (m : Fv v) * A (k : Fv v) := by rw [← map_mul,← Nat.cast_mul,← hk]
      _ ≤ _ := mul_le_of_le_one_right (A.nonneg _) (hle k)
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at hp
  simp only [norm_infiniteProjection_diagonal, NumberField.InfinitePlace.map_natCast,
    ← Finset.prod_attach V, IsTotallyComplex.mult_eq] at hp
  rw [show V.attach = (Finset.univ : Finset V) by ext; simp] at hp
  have he := congrArg Real.sqrt hp
  rw [Real.sqrt_mul (by positivity), Real.sqrt_prod _ (fun _ _ => by positivity),
    Real.sqrt_prod _ (fun _ _ => by positivity), Real.sqrt_one] at he
  simp only [Real.sqrt_sq (Nat.cast_nonneg m)] at he
  simp only [kpFinitePlace_residueAbs_natCast, ← Complex.ofReal_prod, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,he,Complex.ofReal_one]

/-- Arithmetic cancellation for the finite test factors and the complex powers. -/
def KPTraceDegreeProductStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
    (V : Finset (Global.FinitePlace K)) (d : ∀ v : V, C.Component v.val),
    (∀ w ∉ V, HeightOneSpectrum.adicAbv K w (n : K) = 1) →
    let D := kpCenterDegree (r+1) n c
    (∏ _w : Global.InfinitePlace K, (n : ℂ) ^ (r+1) / D) *
      (∏ v : V, (C.tracePlace (d v)).factor * ((D : ℂ) /
        (LocalField.residueNormalizedAbsoluteValue (HeightOneSpectrum.adicAbv K v.val).Completion
          (D : (HeightOneSpectrum.adicAbv K v.val).Completion) : ℂ))) = 1

theorem kpTraceDegreeProduct : KPTraceDegreeProductStatement := by
  intro K _ _ _ n r _ hζ c C V d hv D
  have hn := kpTrace_sqrt_product V hv (dvd_refl n)
  have hd := kpTrace_sqrt_product V hv (kpCenterDegree_dvd (r+1) n c)
  let F := fun v : V => (HeightOneSpectrum.adicAbv K v.val).Completion
  have he (v : V) : (C.tracePlace (d v)).factor * ((D : ℂ) /
      (LocalField.residueNormalizedAbsoluteValue (F v) (D : F v) : ℂ)) =
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue (F v) (n : F v)) : ℂ) ^ (r+1) /
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue (F v) (D : F v)) : ℂ) :=
    (C.tracePlace (d v)).factor_degree
  have hprod := Finset.prod_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun v _ => he v)
  erw [hprod]
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,div_mul_div_comm,
    Finset.prod_pow,Finset.prod_pow,← mul_pow]
  exact (congrArg₂ (fun a b : ℂ => a ^ (r+1) / b) hn hd).trans (by simp)

end Langlands.KazhdanPatterson
