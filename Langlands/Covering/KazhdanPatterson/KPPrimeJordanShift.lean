import Langlands.Covering.KazhdanPatterson.KPIntegralFactorAssembly
import Langlands.Covering.KazhdanPatterson.KPIrreducibleHilbertWeight
import Langlands.Covering.KazhdanPatterson.KPPrimeUnitRescaling
import Langlands.BaseChange.ResidualTraceTest

/-! # Weighted shift at an irreducible prime Jordan block -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open ValuativeRel AffineGeneric IntegralMatrixReduction _root_.Matrix GeneralLinearGroup
open _root_.Polynomial BaseChange JacquetLanglands LocalField Unramified CharZeroLocalField

variable {F L : Type} [Field F]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {n d r : ℕ} [NeZero n]

local notation "J" => integralSubgroup (Fin d) 𝒪[L]

private theorem reduce_unipotent {g s u : GeneralLinear d L}
    (hj : IsTopologicalJordanDecomposition (residueChar L) g s u)
    (hs : IsIntegralMatrix s.val) (hu : IsIntegralMatrix u.val)
    (hir : Irreducible (reduce s.val).charpoly) : reduce u.val = 1 := by
  have hc : Commute (reduce s.val) (reduce u.val) := by
    change reduce s.val * reduce u.val = reduce u.val * reduce s.val
    rw [← reduce_mul hs hu, ← reduce_mul hu hs, show s.val * u.val = u.val * s.val from
      congrArg Units.val hj.2.1.eq]
  obtain ⟨e, he⟩ := (hj.2.2.2.eventually (ResidualTrace.eventually_entries_close 1)).exists
  let : Fact (residueChar L).Prime := ⟨residueChar_prime L⟩
  apply kpCentralizer_pow_char hir hc (residueChar L) e
  rw [← kp_reduce_pow hu, reduce_eq_of_small_sub (N := 1) _ isIntegralMatrix_one, reduce_one]
  simpa only [IsSmallMatrix, Units.val_pow_eq_pow_val, Units.val_one, Matrix.sub_apply] using he

omit [NeZero n] in
private theorem nonscalar_unipotent {g s u : GeneralLinear d L} {x : Lˣ}
    (hd : d.Prime) (hj : IsTopologicalJordanDecomposition (residueChar L) g s u)
    (hr : IsRegularSemisimple (g ^ n)) (hx : s.val ^ n = algebraMap L _ x) :
    u.val ∉ (algebraMap L (Matrix (Fin d) (Fin d) L)).range := by
  rintro ⟨y, hy⟩
  have he : (g ^ n).val = diagonal (fun _ => (x : L) * y ^ n) := by
    rw [(hj.pow n).1, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      hx, ← hy, ← map_pow, ← map_mul]
    rfl
  unfold IsRegularSemisimple at hr
  rw [he, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hr
  exact hd.ne_one (hr.of_pow (irreducible_X_sub_C _).not_isUnit hd.ne_zero).2

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [NeZero n] in
private theorem scalar_unit {s : GeneralLinear d L} {x : Lˣ} (hd : d.Prime)
    (hs : s ∈ J) (hx : s.val ^ n = algebraMap L _ x) : valuation L (x : L) = 1 := by
  have hv : valuation L (determinant (s ^ n) : L) = 1 := (mem_unitGroup_iff_valuation _).1
    ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup (FML.ringOfIntegers L) (Subgroup.pow_mem _ hs n)))
  change valuation L (Matrix.det (s ^ n).val) = 1 at hv
  rw [Units.val_pow_eq_pow_val, hx, Algebra.algebraMap_eq_smul_one, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, map_pow] at hv
  exact (pow_eq_one_iff_of_nonneg zero_le hd.ne_zero).mp hv

/-- Prime Jordan blocks give a shift between two elements with irreducible reduction
and a relative unit comparison for all constants satisfying the numerical shift law. -/
def KPPrimeJordanShift {F L : Type} [Field F] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L]
    (r : ℕ) {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hζL : (primitiveRoots n L).Nonempty) (k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id) →
  (k = 1 ∨ k = -1) → Function.Injective ε → valuation L (n : L) = 1 →
  ∀ d : ℕ, d.Prime → d ≤ r → ∀ (g s u : GeneralLinear d L) (x : Lˣ),
    IsTopologicalJordanDecomposition (residueChar L) g s u →
    s ∈ integralSubgroup (Fin d) 𝒪[L] → u ∈ integralSubgroup (Fin d) 𝒪[L] →
    IsRegularSemisimple (g ^ n) → s.val ^ n = algebraMap L _ x → Irreducible s.val.charpoly →
    Irreducible (reduce g.val).charpoly ∧
    ∃ (π : 𝒪[L]) (a : ℕ) (η : L) (b : GeneralLinear d L), Irreducible π ∧
      valuation L (η - 1) < 1 ∧ b ∈ integralSubgroup (Fin d) 𝒪[L] ∧
      Irreducible (reduce b.val).charpoly ∧ u.val = η • (1 + (π : L) ^ a • b.val) ∧
      ∀ A B : ℂ, A * ((-1 : ℂ) ^ (((d - 1 : ℕ) : ℤ) * a) *
        cyclicInducedSlopeScalingFactor d 1 (residueCardinality L) (a * d)) = B →
      RelativeUnitComparison (integralSubgroup (Fin d) 𝒪[L]) g u
        (ε.comp ((kpIntegralHilbertWeight hζ hζL k x).comp (determinant (n := d))))⁻¹ A B

set_option maxHeartbeats 800000 in
theorem kpPrimeJordanShift [CharZero L] [Algebra F L]
    (hζ : (primitiveRoots n F).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    (k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : KPPrimeJordanShift r hζ hζL k ε := by
  intro hc hk hε hn d hd hdr g s u x hj hs hu hr hx hir
  have hv := scalar_unit hd hs hx
  have hs' : IsIntegralMatrix s.val := ((mem_integralSubgroup _ _ _).mp hs).1
  have hu' : IsIntegralMatrix u.val := ((mem_integralSubgroup _ _ _).mp hu).1
  have hred := kpResidualScalarPower hc hn hζL d hd.one_lt hdr s.val x hs' hv hx hir
  have h1 := reduce_unipotent hj hs' hu' hred
  have hg : Irreducible (reduce g.val).charpoly := by
    rw [hj.1, Units.val_mul, reduce_mul hs' hu', h1, mul_one]
    exact hred
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨a, η, b, hη, hb, hirb, he⟩ := kpPrimeUnitRescaling hd π hπ s.val u.val hs' hu' hred h1
    (show Commute s.val u.val from congrArg Units.val hj.2.1.eq) (nonscalar_unipotent hd hj hr hx)
  refine ⟨hg, π, a, η, b, hπ, hη, hb, hirb, he, ?_⟩
  obtain ⟨hidx, hunit⟩ := kpIrreducibleHilbertWeight hζ hζL k ε hk hε hn d s x hv hx hir
  obtain _ | m := d
  · exact (hd.ne_zero rfl).elim
  exact kpResidualUnitShift _ hidx hunit hπ a η hη g u b (hj.1.symm ▸ Subgroup.mul_mem _ hs hu)
    hu hb hg hirb he

end Langlands.KazhdanPatterson
