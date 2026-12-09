import Langlands.BaseChange.KappaCharacterCovariance
import Langlands.BaseChange.KappaParabolicConstantTerm
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # The twisted trace of the determinant-weighted compact average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory
  ParabolicConstantTerm _root_.Topology

universe u v uV

private theorem partialIntegral_apply_linear
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] (D : SchwartzBruhat X →ₗ[ℂ] ℂ)
    (q : SchwartzBruhat (X × Y)) :
    D (q.partialIntegral ν) =
      ∫ y, D (q.compLeftInverse (fun x => (x, y)) Prod.fst
        (continuous_id.prodMk continuous_const) continuous_fst (fun _ => rfl)) ∂ν := by
  obtain ⟨N, a, b, hq⟩ := q.exists_tensor_expansion
  have hpart : q.partialIntegral ν = ∑ j : Fin N, (∫ y, b j y ∂ν) • a j := by
    apply schwartzBruhat_ext
    intro x
    simp only [SchwartzBruhat.partialIntegral_apply, hq, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ (fun j _ => ((b j).integrable ν).const_mul (a j x))]
    simp only [integral_const_mul, mul_comm]
  have hslice (y : Y) :
      q.compLeftInverse (fun x => (x, y)) Prod.fst
          (continuous_id.prodMk continuous_const) continuous_fst (fun _ => rfl) =
        ∑ j : Fin N, b j y • a j := by
    apply schwartzBruhat_ext
    intro x
    simp only [SchwartzBruhat.compLeftInverse_apply, hq, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [hpart, hslice, map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum _ (fun j _ => ((b j).integrable ν).mul_const (D (a j)))]
  simp only [integral_mul_const]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "G" => GeneralLinear n F
local notation "K" => standardMaximalCompact F n

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable [MeasurableSpace (standardMaximalCompact F n)] [BorelSpace (standardMaximalCompact F n)]
  (κ : Fˣ →* Circle) (hκ : Continuous κ)

/-- A clopen cutoff invariant under compact conjugation commutes with the weighted average. -/
theorem kappaCompactAverage_cutoff (ν : Measure (standardMaximalCompact F n))
    [IsFiniteMeasureOnCompacts ν] {S : Set (GeneralLinear n F)} (hS : IsClopen S)
    (hconj : ∀ (k : standardMaximalCompact F n) (g : GeneralLinear n F),
      k.val⁻¹ * g * k.val ∈ S ↔ g ∈ S)
    (f : SchwartzBruhat (GeneralLinear n F)) :
    kappaCompactAverage F κ hκ ν (SchwartzBruhat.cutoff hS f) =
      SchwartzBruhat.cutoff hS (kappaCompactAverage F κ hκ ν f) := by
  apply schwartzBruhat_ext
  intro g
  rw [kappaCompactAverage_apply, SchwartzBruhat.cutoff_apply]
  by_cases hg : g ∈ S
  · simp only [SchwartzBruhat.cutoff_apply, Set.indicator_of_mem ((hconj _ _).mpr hg),
      Set.indicator_of_mem hg, kappaCompactAverage_apply]
  · have hk (k : K) : k.val⁻¹ * g * k.val ∉ S := fun h => hg ((hconj k g).mp h)
    simp only [SchwartzBruhat.cutoff_apply, Set.indicator_of_notMem (hk _),
      Set.indicator_of_notMem hg, mul_zero, integral_zero]

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GeneralLinear n F) V}

/-- The determinant-weighted average with the normalized Haar measure of the standard
maximal compact preserves every distribution with the corresponding twist. -/
def KappaCompactAverageTraceStatement (hρ : IsAdmissible ρ) (A : Module.End ℂ V) : Prop :=
  IsKappaIntertwiner κ ρ A →
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (f : SchwartzBruhat G),
      twistedDistribution μ ρ hρ A (kappaCompactAverage F κ hκ (standardCompactHaar F n) f) =
        twistedDistribution μ ρ hρ A f

theorem twistedDistribution_kappaCompactAverage (hρ : IsAdmissible ρ) (A : Module.End ℂ V) :
    KappaCompactAverageTraceStatement κ hκ hρ A := by
  intro hA μ _ f
  let ν : Measure K := standardCompactHaar F n
  let D := twistedDistribution μ ρ hρ A
  let χ := kappaDeterminantCharacter κ n
  let q := kappaConjugationKernel F κ hκ f
  let slice (k : K) := q.compLeftInverse (fun g => (g, k)) Prod.fst
    (continuous_id.prodMk continuous_const) continuous_fst (fun _ => rfl)
  change D (q.partialIntegral ν) = D f
  have hs (k : K) : D (slice k) = D f := by
    let e := twistedConjugationHomeomorph (MonoidHom.id G) k.val⁻¹
    have hslice : slice k = (χ k.val : ℂ) • Hecke.TestFunction.pullback e f := by
      apply schwartzBruhat_ext
      intro g
      change q (g, k) = (χ k.val : ℂ) * f (e g)
      simp [q, e, χ]
    have hmod : Distribution.renardModular k.val⁻¹ = 1 :=
      (Distribution.RenardModular.regularity G).2.2.2 K
        (isCompact_standardMaximalCompact F n) _ (inv_mem k.property)
    have hcov := twistedDistribution_kappaConjugation μ (χ := χ) (hρ := hρ) (hA.2 k.val⁻¹) f
    change D (Hecke.TestFunction.pullback e f) = _ at hcov
    rw [hslice, map_smul, smul_eq_mul, hcov, hmod, NNReal.coe_one, Complex.ofReal_one, one_mul,
      ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]
  calc
    D (q.partialIntegral ν) = ∫ k, D (slice k) ∂ν := partialIntegral_apply_linear ν D q
    _ = D f := by simp only [hs, integral_const, probReal_univ, one_smul]

end Langlands.BaseChange
