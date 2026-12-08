import Langlands.HarmonicAnalysis.JacquetActionStableTransport
import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.Plancherel.StandardIntertwiningMeasure
import Langlands.Representation.RankinSelberg.RationalEvaluation

/-! # Uniqueness and rescaling in the Levi-normalized coefficient relation -/

noncomputable section

open MeasureTheory

universe uF uH uV

namespace Langlands.Shahidi

open HarmonicAnalysis RankinSelberg RationalEvaluation SmoothWeakIntegral
open scoped NNReal

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
variable {H : Type uH} [Group H] [TopologicalSpace H]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F) (ρ : Representation ℂ H V)
  (ℓ ℓ' : V →ₗ[ℂ] ℂ) (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F))
  (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F))

section Pointwise

variable {m n ψ ρ ℓ ℓ' μ μJ μJ'}

/-- A local coefficient at one function is nonzero. -/
theorem SatisfiesLeviLocalCoefficientEquation.ne_zero
    {f : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V} {c : ℂ}
    (h : SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f c) : c ≠ 0 :=
  h.1

/-- (0.3) without inverses: `c ≠ 0` and `c λ'(A f) = λ(f)`. -/
theorem satisfiesLeviLocalCoefficientEquation_iff_mul
    {f : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V} {c : ℂ} :
    SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f c ↔
      c ≠ 0 ∧
        ∃ (A : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V) (z z' : ℂ),
          HasIntertwiningIntegral (m + 1) (n + 1) ρ μ f A ∧
          HasLeviJacquetIntegral m n ψ ℓ μJ f z ∧
          HasLeviSwappedJacquetIntegral m n ψ ℓ' μJ' A z' ∧
          c * z' = z := by
  refine and_congr_right fun hc => ?_
  simp only [eq_inv_mul_iff_mul_eq₀ hc]

section Unique

variable [IsTopologicalGroup H]
  (hcofinal : ∀ K : OpenSubgroup H, ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ L ≤ K)
  (hρ : IsSmooth ρ)
  (hsource : HasCommonAdmissibleTruncations
    (GeneralLinear.upperUnipotent (n + 1) F × GeneralLinear.upperUnipotent (m + 1) F)
    (Matrix (Fin (n + 1)) (Fin (m + 1)) F))
  (htarget : HasCommonAdmissibleTruncations
    (GeneralLinear.upperUnipotent (m + 1) F × GeneralLinear.upperUnipotent (n + 1) F)
    (Matrix (Fin (m + 1)) (Fin (n + 1)) F))

include hcofinal hρ hsource htarget in
/-- For one function whose Jacquet integral is nonzero, (0.3) determines `c`. -/
theorem SatisfiesLeviLocalCoefficientEquation.unique
    {f : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V} {c c' z : ℂ}
    (hz : HasLeviJacquetIntegral m n ψ ℓ μJ f z) (hz0 : z ≠ 0)
    (h : SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f c)
    (h' : SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f c') : c = c' := by
  obtain ⟨-, A, z₁, z₁', hA, hz₁, hz₁', rfl⟩ := h
  obtain ⟨-, B, z₂, z₂', hB, hz₂, hz₂', heq⟩ := h'
  obtain rfl := hA.unique hcofinal hρ hB
  obtain rfl := HasActionStableIntegral.unique hsource hz₁ hz
  obtain rfl := HasActionStableIntegral.unique hsource hz₂ hz
  obtain rfl := HasActionStableIntegral.unique htarget hz₁' hz₂'
  exact inv_inj.1 (mul_right_cancel₀ hz0 heq)

include hcofinal hρ hsource htarget in
/-- The local coefficient on `S` is unique once some `f ∈ S` has a nonzero
Jacquet integral. -/
theorem IsLeviLocalCoefficientAt.unique
    {S : Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → V)} {c c' : ℂ}
    (hS : ∃ f ∈ S, ∃ z, HasLeviJacquetIntegral m n ψ ℓ μJ f z ∧ z ≠ 0)
    (h : IsLeviLocalCoefficientAt m n ψ ρ ℓ ℓ' μ μJ μJ' S c)
    (h' : IsLeviLocalCoefficientAt m n ψ ρ ℓ ℓ' μ μJ μJ' S c') : c = c' := by
  obtain ⟨f, hf, z, hz, hz0⟩ := hS
  exact (h f hf).unique hcofinal hρ hsource htarget hz hz0 (h' f hf)

end Unique

end Pointwise

section Rational

variable (q : ℕ)

variable {m n ψ ρ ℓ ℓ' μ μJ μJ' q}

/-- The nonzero values on the right half-plane exclude the zero rational function. -/
theorem IsLeviLocalCoefficient.ne_zero
    {S : ℂ → Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → V)} {C : RatFunc ℂ}
    (h : IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C) : C ≠ 0 := by
  obtain ⟨r, hr⟩ := h
  have hs : r < ((r + 1 : ℝ) : ℂ).re := by simp
  obtain ⟨_, ⟨f, hf, _⟩, hC⟩ := hr _ hs
  intro hzero
  exact (hC f hf).ne_zero (by simp [hzero])

/-- The local coefficient is unique when `q > 1`. -/
theorem IsLeviLocalCoefficient.unique [IsTopologicalGroup H]
    (hcofinal : ∀ K : OpenSubgroup H, ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ L ≤ K)
    (hρ : IsSmooth ρ) (hq : 1 < q)
    (hsource : HasCommonAdmissibleTruncations
      (GeneralLinear.upperUnipotent (n + 1) F × GeneralLinear.upperUnipotent (m + 1) F)
      (Matrix (Fin (n + 1)) (Fin (m + 1)) F))
    (htarget : HasCommonAdmissibleTruncations
      (GeneralLinear.upperUnipotent (m + 1) F × GeneralLinear.upperUnipotent (n + 1) F)
      (Matrix (Fin (m + 1)) (Fin (n + 1)) F))
    {S : ℂ → Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → V)} {C C' : RatFunc ℂ}
    (h : IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C)
    (h' : IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C') : C = C' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ha'⟩ := h'
  have hre : ∀ t ∈ Set.Ioi (max a a'), a < (t : ℂ).re ∧ a' < (t : ℂ).re := fun t ht => by
    rw [Complex.ofReal_re]
    exact max_lt_iff.1 ht
  apply rationalFunction_eq_of_infinite_eval_eq C C'
    ((fun t : ℝ => spectralPoint q t) '' Set.Ioi (max a a'))
    ((Set.Ioi_infinite _).image (spectralPoint_ofReal_injective hq).injOn)
  · rintro x ⟨t, ht, rfl⟩
    exact (ha t (hre t ht).1).1
  · rintro x ⟨t, ht, rfl⟩
    exact (ha' t (hre t ht).2).1
  · rintro x ⟨t, ht, rfl⟩
    obtain ⟨-, hS, hC⟩ := ha t (hre t ht).1
    obtain ⟨-, -, hC'⟩ := ha' t (hre t ht).2
    exact hC.unique hcofinal hρ hsource htarget hS hC'

/-- Rescaling the intertwining measure by `a` divides the coefficient by `a`.
A common positive rescaling of the Jacquet measures cancels. -/
theorem IsLeviLocalCoefficient.smul_measure {q : ℕ}
    {S : ℂ → Set (GeneralLinear (m + 1 + (n + 1)) F → V)} {C : RatFunc ℂ}
    (h : IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C)
    {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' (a • μ) (b • μJ) (b • μJ') q S
      ((a : ℂ)⁻¹ • C) := by
  obtain ⟨r, hr⟩ := h
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  refine ⟨r, fun s hs => ?_⟩
  obtain ⟨hd, ⟨f, hf, z, hz, hz0⟩, hC⟩ := hr s hs
  have hd' : RegularAt (RatFunc.C (a : ℂ)⁻¹) (spectralPoint q s) := by
    simpa only [RegularAt, RatFunc.denom_C, Polynomial.eval_one] using (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [RatFunc.smul_eq_C_mul]
  refine ⟨hd'.mul hd, ⟨f, hf, (b : ℂ) * z, HasActionStableIntegral.smul_measure_nnreal hz b,
    mul_ne_zero hbC hz0⟩, ?_⟩
  intro g hg
  obtain ⟨hc, A, v, v', hA, hv, hv', he⟩ :=
    satisfiesLeviLocalCoefficientEquation_iff_mul.mp (hC g hg)
  rw [RationalEvaluation.eval_mul hd' hd, RatFunc.eval_C, RingHom.id_apply,
    satisfiesLeviLocalCoefficientEquation_iff_mul]
  refine ⟨mul_ne_zero (inv_ne_zero haC) hc,
    (a : ℂ) • A, (b : ℂ) * v, (a : ℂ) * ((b : ℂ) * v'),
    fun x => (hA x).smul_measure_nnreal a, HasActionStableIntegral.smul_measure_nnreal hv b, ?_, ?_⟩
  · change HasActionStableIntegral _ _ (swappedJacquetIntegrand m n ψ ℓ' ((a : ℂ) • A)) _
    rw [map_smul]
    exact (HasActionStableIntegral.smul_measure_nnreal hv' b).smul _
  · calc
      _ = (b : ℂ) * (RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) C * v') := by
        field_simp
      _ = _ := by rw [he]

end Rational

end Langlands.Shahidi
