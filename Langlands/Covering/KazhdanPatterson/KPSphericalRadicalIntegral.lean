import Langlands.Covering.KazhdanPatterson.KPSphericalRadicalCoordinates
import Langlands.Covering.KazhdanPatterson.KPSphericalRecursionCriterion
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Normalized radical integrals from spherical eigenvalues -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open Multiplicative Finset MeasureTheory Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa
  SphericalLattice Langlands.Conductor

variable {m : ℕ}
local notation "L" => Fin (m + 1) → ℤ
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ

private theorem extract {ι : Type*} (s : Finset ι) (B : ι → (L)) (c : ι → ℂ)
    (a : ℂˣ) (b : L) (hl : ∀ i ∈ s, B i (Fin.last m) = b (Fin.last m))
    (h : ∀ z : X, z (ofAdd 1) = a → ∑ i ∈ s, c i * (z (ofAdd (B i)) : ℂ) = 0) :
    ∑ i ∈ s.filter (fun i => B i = b), c i = 0 := by
  have he := sum_fiber_eq_zero s B c a h (normalize b)
  have hf : s.filter (fun i => normalize (B i) = normalize b) = s.filter (fun i => B i = b) := by
    refine filter_congr fun i hi => ⟨fun h' => ?_, fun h' => congrArg _ h'⟩
    funext j
    simpa only [SphericalLattice.normalize, hl i hi, sub_left_inj] using congrFun h' j
  rw [hf] at he
  apply mul_right_cancel₀ (Units.ne_zero (a ^ b (Fin.last m)))
  rw [zero_mul, sum_mul, ← he]
  exact sum_congr rfl fun i hi => by rw [hl i (mem_filter.mp hi).1]

private theorem extract_pair {ι ι' : Type*} (s : Finset ι) (t : Finset ι')
    (B : ι → (L)) (D : ι' → (L)) (c : ι → ℂ) (d : ι' → ℂ) (a : ℂˣ) (b : L)
    (hl : ∀ i ∈ s, B i (Fin.last m) = b (Fin.last m))
    (hl' : ∀ j ∈ t, D j (Fin.last m) = b (Fin.last m))
    (h : ∀ z : X, z (ofAdd 1) = a → ∑ i ∈ s, c i * (z (ofAdd (B i)) : ℂ) =
      ∑ j ∈ t, d j * (z (ofAdd (D j)) : ℂ)) :
    ∑ i ∈ s.filter (fun i => B i = b), c i = ∑ j ∈ t.filter (fun j => D j = b), d j := by
  have he := extract (s.disjSum t) (Sum.elim B D) (Sum.elim c (-d)) a b (by
    rintro (i|j) hi
    · exact hl i (inl_mem_disjSum.mp hi)
    · exact hl' j (inr_mem_disjSum.mp hi)) (by
    intro z hz
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, sum_neg_distrib,
      h z hz, add_neg_cancel])
  rw [sum_filter, sum_disjSum] at he
  have hn (j : ι') : (if D j = b then -d j else 0) = -(if D j = b then d j else 0) := by
    split <;> simp
  rw [sum_filter, sum_filter]
  change (∑ i ∈ s, if B i = b then c i else 0) +
    (∑ j ∈ t, if D j = b then -d j else 0) = 0 at he
  simpa only [hn, sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using he

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E C : Type*} [Group E] [Group C] (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  {R : Type*} [MeasurableSpace R] (μ : Measure R)
local notation "Q" => E ⧸ (M.κ.range ⊔ M.ζ.range)
local notation "U" => upperUnipotent (m + 1) F
local notation "I" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m

variable (r : R → upperUnipotent (m + 1) F)
  (hμ : ∀ x : upperUnipotent (m + 1) F,
    MeasurableSet {y | (x⁻¹ * r y).val ∈ integralSubgroup (ValuativeRel.valuation F).integer m} ∧
    μ {y | (x⁻¹ * r y).val ∈ integralSubgroup (ValuativeRel.valuation F).integer m} = 1)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hμ in
private theorem integral_of_reps {φ : E → ℂ} (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ)
    (s : Finset (Q)) (b : L) (u : (Q) → (U))
    (hrep : ∀ q ∈ s, q = QuotientGroup.mk (M.t (ofAdd b) * M.nU (u q)))
    (hcov : ∀ y : U, φ (M.t (ofAdd b) * M.nU y) ≠ 0 → ∃ q ∈ s, ((u q)⁻¹ * y).val ∈ I) :
    (∫ y, φ (M.t (ofAdd b) * M.nU (r y)) ∂μ) = ∑ q ∈ s, φ (M.t (ofAdd b) * M.nU (u q)) := by
  classical
  let f (x : U) := φ (M.t (ofAdd b) * M.nU x)
  let S (q : Q) : Set R := {y | ((u q)⁻¹ * r y).val ∈ I}
  have hval (q : Q) (y : R) (hy : y ∈ S q) : f (r y) = f (u q) := by
    have hk : M.nU ((u q)⁻¹ * r y) ∈ M.κ.range := ⟨⟨_, hy⟩, (M.nU_eq_κ _ _ rfl).symm⟩
    simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left, f] using
      hφ.right_mul (M.t (ofAdd b) * M.nU (u q)) hk
  have heq : (fun y => f (r y)) = fun y => ∑ q ∈ s, (S q).indicator (fun _ => f (u q)) y := by
    funext y
    by_cases hn : f (r y) = 0
    · rw [hn]
      symm
      apply sum_eq_zero
      intro q _
      by_cases hy : y ∈ S q
      · rw [Set.indicator_of_mem hy, ← hval q y hy, hn]
      · exact Set.indicator_of_notMem hy _
    obtain ⟨q, hq, hy⟩ := hcov (r y) hn
    rw [sum_eq_single_of_mem q hq, Set.indicator_of_mem (show y ∈ S q from hy) (fun _ => f (u q)), ← hval q y hy]
    intro p hp hpq
    apply Set.indicator_of_notMem
    intro hpy
    apply hpq
    rw [hrep p hp, hrep q hq, (M.radical_mk_eq_iff b (u p) (r y)).mpr hpy,
      (M.radical_mk_eq_iff b _ _).mpr hy]
  change (∫ y, f (r y) ∂μ) = ∑ q ∈ s, f (u q)
  rw [heq, integral_finsetSum]
  · refine sum_congr rfl fun q _ => ?_
    rw [integral_indicator_const _ (hμ (u q)).1, measureReal_def, (hμ (u q)).2,
      ENNReal.toReal_one, one_smul]
  · intro q _
    exact (integrableOn_const (by unfold S; rw [(hμ (u q)).2]; exact ENNReal.one_ne_top)).integrable_indicator
      (hμ (u q)).1

include hμ in
private theorem expansion_with_integral {φ : E → ℂ}
    (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ)
    (hf : (Function.support (fun q : Q => φ q.out)).Finite) (b : L) :
    ∃ (s : Finset (Q)) (B : (Q) → (L)) (c : (Q) → ℂ),
      (∀ q ∈ s, B q (Fin.last m) = b (Fin.last m)) ∧
      (∀ z : X, z (ofAdd 1) = M.χ M.tC → M.sphericalEigenvalue (z * M.latticeModulus) φ =
        ∑ q ∈ s, c q * (z (ofAdd (B q)) : ℂ)) ∧
      (M.latticeModulus (ofAdd b) : ℂ) * (∫ y, φ (M.t (ofAdd b) * M.nU (r y)) ∂μ) =
        ∑ q ∈ s.filter (fun q => B q = b), c q := by
  obtain ⟨s, B, u, hrep, hcov, he⟩ := M.radicalExpansion hφ hf (b (Fin.last m))
  refine ⟨s, B, fun q => (M.latticeModulus (ofAdd (B q)) : ℂ) *
    φ (M.t (ofAdd (B q)) * M.nU (u q)), fun q hq => (hrep q hq).1, ?_, ?_⟩
  · intro z hz
    rw [he _ (by rw [MonoidHom.mul_apply, M.latticeModulus_one, mul_one, hz])]
    refine sum_congr rfl fun q _ => ?_
    rw [MonoidHom.mul_apply, Units.val_mul]
    ring
  · let t := s.filter (fun q => B q = b)
    have ht (q : Q) (hq : q ∈ t) : q = QuotientGroup.mk (M.t (ofAdd b) * M.nU (u q)) := by
      obtain ⟨hq, hB⟩ := mem_filter.mp hq
      exact hB ▸ (hrep q hq).2
    have hc (y : U) (hy : φ (M.t (ofAdd b) * M.nU y) ≠ 0) :
        ∃ q ∈ t, ((u q)⁻¹ * y).val ∈ I := by
      obtain ⟨q, hq, hB, h⟩ := hcov b y rfl hy
      exact ⟨q, mem_filter.mpr ⟨hq, hB⟩, h⟩
    rw [M.integral_of_reps μ r hμ hφ t b u ht hc, mul_sum]
    exact sum_congr rfl fun q hq => by simp only [(mem_filter.mp hq).2]

variable {E' C' : Type*} [Group E'] [Group C']
  (N : CoverSphericalModel (ValuativeRel.valuation F) m E' C')

/-- The normalized integrals on the two power lattices agree at every exponent. -/
def NormalizedRadicalComparison (φ : E → ℂ) (ψ : E' → ℂ) : Prop :=
  ∀ b : L, (M.latticeModulus (ofAdd b) : ℂ) * (∫ y, φ (M.t (ofAdd b) * M.nU (r y)) ∂μ) =
    (N.latticeModulus (ofAdd b) : ℂ) * (∫ y, ψ (N.t (ofAdd b) * N.nU (r y)) ∂μ)

include hμ in
theorem normalizedRadicalComparison {φ : E → ℂ} {ψ : E' → ℂ}
    (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ)
    (hψ : IsSphericalHeckeFunction N.κ.range N.ζ N.χ ψ)
    (hf : (Function.support (fun q : Q => φ q.out)).Finite)
    (hg : (Function.support (fun q : E' ⧸ (N.κ.range ⊔ N.ζ.range) => ψ q.out)).Finite)
    (hC : M.χ M.tC = N.χ N.tC)
    (he : ∀ z : X, z (ofAdd 1) = M.χ M.tC →
      M.sphericalEigenvalue (z * M.latticeModulus) φ = N.sphericalEigenvalue (z * N.latticeModulus) ψ) :
    M.NormalizedRadicalComparison μ r N φ ψ := by
  intro b
  obtain ⟨s, B, c, hl, hs, hi⟩ := M.expansion_with_integral μ r hμ hφ hf b
  obtain ⟨t, D, d, hl', ht, hj⟩ := N.expansion_with_integral μ r hμ hψ hg b
  rw [hi, hj]
  apply extract_pair s t B D c d (M.χ M.tC) b hl hl'
  intro z hz
  rw [← hs z hz, ← ht z (hz.trans hC), he z hz]

open GeneralLinear.CartanQuotient GeneralLinear.IwasawaCartan

/-- The lattice normalization is the diagonal half modulus even away from the dominant cone. -/
theorem latticeModulus_eq_halfModulus (ho : FML.ord F (M.ϖ : F) = 1) (b : L) :
    (M.latticeModulus (ofAdd b) : ℂ) =
      (kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ b) ^ M.n) : ℂ) := by
  let q := LocalField.residueCardinality F
  have hq : (0 : ℝ) < q := residueCardinality_pos
  have hm : 0 ≤ kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ b) ^ M.n) := by
    unfold kpDiagonalHalfModulus
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> positivity
  have he (i j : Fin (m+1)) :
      LocalField.residueNormalizedAbsoluteValue F
        ((((uniformizerDiagonal M.ϖ b ^ M.n) i : Fˣ) : F) / (uniformizerDiagonal M.ϖ b ^ M.n) j) =
        ((q : ℝ) ^ (-(b i - b j))) ^ M.n := by
    simp only [Pi.pow_apply, uniformizerDiagonal, Units.val_pow_eq_pow_val, ← div_pow,
      map_pow, map_div₀, abv_uniformizer_zpow ho, ← zpow_sub₀ hq.ne', neg_sub_neg, q]
    rw [neg_sub]
  rw [latticeModulus_apply, toAdd_ofAdd, ← Complex.ofReal_zpow]
  apply congrArg Complex.ofReal
  apply (sq_eq_sq₀ (by change 0 ≤ Real.sqrt (q : ℝ) ^ _; positivity) hm).mp
  rw [← zpow_ofNat, ← zpow_mul, mul_comm _ (2 : ℤ), zpow_mul, zpow_ofNat, Real.sq_sqrt hq.le]
  unfold kpDiagonalHalfModulus
  simp only [← prod_filter, ← prod_pow]
  simp only [Real.sq_sqrt (AbsoluteValue.nonneg _ _)]
  simp only [he, prod_pow, prod_zpow_eq_zpow_sum hq.ne', sum_neg_distrib]
  change (q : ℝ) ^ (-(M.n : ℤ) * degree b) = ((q : ℝ) ^ (-degree b)) ^ M.n
  rw [← zpow_natCast, ← zpow_mul, neg_mul, neg_mul, mul_comm]

include hμ in
/-- The permutation recursion identifies normalized integrals on each Cartan basis element. -/
theorem normalizedRadicalComparison_of_recursion [TopologicalSpace E] [IsTopologicalGroup E]
    [TopologicalSpace E'] [IsTopologicalGroup E'] (hM : M.HasSphericalRecursion)
    (hN : N.HasSphericalRecursion) (hC : M.χ M.tC = N.χ N.tC)
    (hn : M.n = 1) (hπ : N.ϖ = M.ϖ) (ho : FML.ord F (M.ϖ : F) = 1)
    (hc : IsCompact (M.κ.range : Set E)) (hop : IsOpen (M.κ.range : Set E))
    (hc' : IsCompact (N.κ.range : Set E')) (hop' : IsOpen (N.κ.range : Set E'))
    (d : SphericalDominantExponents m) :
    M.NormalizedRadicalComparison μ r N (M.normalizedCartanFunction d) (N.normalizedCartanFunction d) := by
  have hf := (M.isSphericalCosetFunction_normalizedCartanFunction d).isSphericalHeckeFunction
    M.κ.range M.χ M.ζ_comm
  have hg := (N.isSphericalCosetFunction_normalizedCartanFunction d).isSphericalHeckeFunction
    N.κ.range N.χ N.ζ_comm
  apply M.normalizedRadicalComparison μ r hμ N hf hg (finite_support_on_quotient _ hc hop hf)
    (finite_support_on_quotient _ hc' hop' hg) hC
  intro z hz
  have hω : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, M.latticeModulus_one, mul_one, hz]
  have hη : (z * N.latticeModulus) (ofAdd 1) = N.χ N.tC := by
    rw [MonoidHom.mul_apply, N.latticeModulus_one, mul_one, hz, hC]
  symm
  apply M.eigenvalue_eq_of_perm N d _ hω hn hπ ho hc' hop' _ hη
  intro V _ _ hV w
  exact M.permAverage_eq_of_recursion N d V hM hN hC
    (hV.trans (M.cartanStabilizer_le N d hn hπ)) hV ho (by rwa [hπ]) w z hz

end Langlands.KazhdanPatterson.CoverSphericalModel
