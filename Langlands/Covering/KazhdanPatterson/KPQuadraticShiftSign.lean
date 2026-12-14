import Langlands.Covering.KazhdanPatterson.KPQuadraticTorsionTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceSymbol

/-! # The quadratic sign of an integral prime shift -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Matrix _root_.Polynomial ValuativeRel AffineGeneric IntegralMatrixReduction
open GeneralLinearGroup (integralSubgroup mem_integralSubgroup)
open CharZeroLocalField LocalField LocalClassField IsDiscreteValuationRing BaseChange

variable {F : Type} [Field F] [ValuativeRel F]
local notation "Mat" => Matrix (Fin 2) (Fin 2) F

private theorem reduce_trace_two {A : Mat} (h : IsIntegralMatrix A) :
    resOf A.trace = (reduce A).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, resOf_add (h 0 0) (h 1 1)]
  rfl

private theorem nonsquare_neg_det {A : Mat} (h : IsIntegralMatrix A)
    (hv : valuation F A.det = 1) (ht : (reduce A).trace = 0)
    (hir : Irreducible (reduce A).charpoly) : ¬ IsSquare (-A.det) := by
  rintro ⟨x, hx⟩
  have vx : valuation F x = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (two_ne_zero : (2 : ℕ) ≠ 0)).mp
    rw [← map_pow, sq, ← hx, Valuation.map_neg, hv]
  have he := congrArg resOf hx
  rw [resOf_neg hv.le, resOf_det h, resOf_mul vx.le vx.le] at he
  apply hir.not_isRoot_of_natDegree_ne_one (by simp [Matrix.charpoly_natDegree_eq_dim]) (x := resOf x)
  simp [IsRoot, Matrix.charpoly_fin_two, ht, sq, ← he]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem reduce_jordan_two {g s u : GeneralLinear 2 F}
    (hj : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hs : IsIntegralMatrix s.val) (hu : IsIntegralMatrix u.val)
    (hir : Irreducible (reduce g.val).charpoly) : reduce g.val = reduce s.val := by
  have hg : IsIntegralMatrix g.val := by rw [hj.1, Units.val_mul]; exact hs.mul hu
  have hc : Commute (reduce g.val) (reduce u.val) := by
    change reduce g.val * reduce u.val = reduce u.val * reduce g.val
    rw [← reduce_mul hg hu, ← reduce_mul hu hg, hj.1, Units.val_mul, ← mul_assoc u.val,
      show u.val * s.val = s.val * u.val from congrArg Units.val hj.2.1.symm.eq]
  obtain ⟨e, he⟩ := (hj.2.2.2.eventually (ResidualTrace.eventually_entries_close 1)).exists
  let : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  have hh : reduce u.val = 1 := by
    apply kpCentralizer_pow_char hir hc (residueChar F) e
    rw [← kp_reduce_pow hu, reduce_eq_of_small_sub (N := 1) _ isIntegralMatrix_one, reduce_one]
    simpa only [IsSmallMatrix, Units.val_pow_eq_pow_val, Units.val_one, Matrix.sub_apply] using he
  rw [hj.1, Units.val_mul, reduce_mul hs hu, hh, mul_one]

variable [CharZero F]

private theorem uniformizer_sign (h₂ : valuation F (2 : F) = 1) {x p : Fˣ}
    (vx : valuation F (x : F) = 1) (hx : ¬ IsSquare (x : F))
    {π : 𝒪[F]} (hπ : Irreducible π) (hp : (p : F) = π) : hilbertSymbol F x p = -1 := by
  refine (Int.units_eq_one_or _).resolve_left fun h => ?_
  obtain ⟨y, hy⟩ := exists_hilbertSymbol_eq_neg_one hx
  obtain ⟨k, w, hw⟩ := exists_units_eq_smul_zpow_of_irreducible hπ y.ne_zero
  let z := Units.map (algebraMap 𝒪[F] F).toMonoidHom w
  have he : y = z * p ^ k := by
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hp, hw, Units.smul_def, Algebra.smul_def]
    rfl
  have vz : valuation F (z : F) = 1 :=
    (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp w.isUnit
  rw [he, map_mul, map_zpow, h, _root_.one_zpow, mul_one,
    hilbertSymbol_eq_one_of_valuation_eq_one h₂ vx vz] at hy
  exact (by decide : (1 : ℤˣ) ≠ -1) hy

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem res_nonzero {x : F} (h : valuation F x = 1) : resOf x ≠ 0 :=
  fun he => (ne_of_lt ((resOf_eq_zero_iff h.le).mp he)) h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem unit_trace_pairing (h₂ : valuation F (2 : F) = 1)
    {A B : Mat} (ha : IsIntegralMatrix A) (hb : IsIntegralMatrix B)
    (hv : valuation F A.det = 1) (ht : A.trace = 0) (hc : Commute A B)
    (hir : Irreducible (reduce B).charpoly) : valuation F (A * B).trace = 1 := by
  apply val_eq_one_of_resOf_ne_zero (ha.mul hb).trace
  rw [reduce_trace_two (ha.mul hb), reduce_mul ha hb]
  apply kpQuadraticTorsionTrace _ _ _ _ _ _ hir
  · have hh := res_nonzero h₂
    rw [show (2 : F) = 1 + 1 from one_add_one_eq_two.symm,
      resOf_add (by simp) (by simp), resOf_one, one_add_one_eq_two] at hh
    exact hh
  · rw [← resOf_det ha]
    exact res_nonzero hv
  · rw [← reduce_trace_two ha, ht, resOf_zero]
  · change reduce A * reduce B = reduce B * reduce A
    rw [← reduce_mul ha hb, ← reduce_mul hb ha, hc.eq]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem det_unit_two {g : GeneralLinear 2 F}
    (hg : g ∈ integralSubgroup (Fin 2) 𝒪[F]) : valuation F g.val.det = 1 :=
  (mem_unitGroup_iff_valuation (GeneralLinear.determinant g)).1
    ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup (FML.ringOfIntegers F) hg))

set_option maxHeartbeats 600000 in
theorem kpSmallPrimeShiftSign_two {n : ℕ} [NeZero n] (he : Even n)
    (hζ : (primitiveRoots n F).Nonempty) (h₂ : valuation F (2 : F) = 1) :
    KPSmallPrimeShiftSign F 2 n := by
  intro g s u x hj hs hu hr hx hir hrg π a η b hπ hη hb hirb hshift
  have hg := hj.1.symm ▸ Subgroup.mul_mem _ hs hu
  have hi : IsIntegralMatrix g.val := ((mem_integralSubgroup _ _ _).mp hg).1
  have hsi : IsIntegralMatrix s.val := ((mem_integralSubgroup _ _ _).mp hs).1
  have hui : IsIntegralMatrix u.val := ((mem_integralSubgroup _ _ _).mp hu).1
  have hbi : IsIntegralMatrix b.val := ((mem_integralSubgroup _ _ _).mp hb).1
  have ht := kpQuadraticScalarPower_trace hζ hir hx
  have htg : (reduce g.val).trace = 0 := by
    rw [reduce_jordan_two hj hsi hui hrg, ← reduce_trace_two hsi, ht, resOf_zero]
  have hd := det_unit_two hg
  have hns := nonsquare_neg_det hi hd htg hrg
  have hπ0 : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hv : valuation F η = 1 :=
    ((valuation F).map_eq_of_sub_lt (x := 1) (y := η) (by rwa [map_one])).trans (map_one _)
  have hη0 : η ≠ 0 := fun h => by simp [h] at hv
  have hc : Commute s.val b.val := by
    have h : s.val * u.val = u.val * s.val := congrArg Units.val hj.2.1.eq
    rw [hshift, mul_smul_comm, smul_mul_assoc] at h
    have hh := smul_right_injective _ hη0 h
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc] at hh
    exact smul_right_injective _ (pow_ne_zero a hπ0) (add_left_cancel hh)
  have v := unit_trace_pairing h₂ hsi hbi (det_unit_two hs) ht hc hirb
  let p := Units.mk0 (π : F) hπ0
  let y := Units.mk0 (η * (s.val * b.val).trace) (mul_ne_zero hη0 (by intro h; simp [h] at v))
  have vy : valuation F (y : F) = 1 := by simp [y, hv, v]
  have ht' : g.val.trace = (↑(y * p ^ a) : F) := by
    rw [hj.1, Units.val_mul, hshift, mul_smul_comm, mul_add, mul_one, mul_smul_comm,
      Matrix.trace_smul, Matrix.trace_add, ht, zero_add, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    simp only [p, y, Units.val_mk0]
    ring
  have vd : valuation F (-g.val.det) = 1 := by rw [Valuation.map_neg, hd]
  let z := Units.mk0 (-g.val.det) (neg_ne_zero.mpr g.det_ne_zero)
  rw [kpRankTwoTraceSign (NeZero.ne n) he g hr, ht', kpQuadraticEntrySign,
    dite_eq_left ⟨neg_ne_zero.mpr g.det_ne_zero, (y * p ^ a).ne_zero⟩]
  rw [show Units.mk0 (↑(y * p ^ a) : F) (y * p ^ a).ne_zero = y * p ^ a from Units.ext rfl]
  change hilbertSymbol F z (y * p ^ a) = _
  rw [map_mul, map_pow, hilbertSymbol_eq_one_of_valuation_eq_one h₂ (a := z) vd vy,
    uniformizer_sign h₂ (x := z) vd hns hπ (show (p : F) = π from rfl), one_mul,
    show 2 - 1 = 1 from rfl, one_mul]

/-- The rank-two shift sign for even degree with rational roots of unity and odd residue characteristic. -/
def KPQuadraticShiftSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n] : Prop :=
  Even n → (primitiveRoots n F).Nonempty → valuation F (2 : F) = 1 → KPSmallPrimeShiftSign F 2 n

theorem kpQuadraticShiftSign {n : ℕ} [NeZero n] : KPQuadraticShiftSign F n :=
  kpSmallPrimeShiftSign_two

end Langlands.KazhdanPatterson
