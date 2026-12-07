import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPictureNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionBruhatUniqueness
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonStrictIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.Archimedean.ComplexJacquetNonvanishing
import Langlands.Representation.Archimedean.ComplexMatrixCoefficientAnalytic
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial

/-! # Nonvanishing of the complex singleton intertwining integrals -/

noncomputable section

open MeasureTheory
open scoped Matrix ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open ComplexPrincipalSeriesExtension ComplexGramFormula ComplexJacquetNonvanishing

set_option backward.isDefEq.respectTransparency false

/-- Almost-everywhere version of `measure_eq_zero_of_integral_mul_polynomial_eq_zero`: without
assuming that `H` has no zeros, the vanishing of all polynomial moments forces `H = 0` almost
everywhere. -/
theorem ae_eq_zero_of_integral_mul_polynomial_eq_zero
    {ι K Y : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace.PseudoMetrizableSpace K]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ρ : Measure Y} {H : Y → ℂ} (hH : Integrable H ρ)
    {Ψ : Y → K} (hΨ : Continuous Ψ) (hΨinj : Function.Injective Ψ)
    (c : ι → C(K, ℝ)) (hc : ∀ k k', (∀ i, c i k = c i k') → k = k')
    (h : ∀ P : MvPolynomial ι ℂ,
      ∫ y, H y * MvPolynomial.eval (fun i => (c i (Ψ y) : ℂ)) P ∂ρ = 0) : H =ᵐ[ρ] 0 := by
  set H' := hH.aestronglyMeasurable.mk H with hH'def
  have hH'm : StronglyMeasurable H' := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hHH' : H =ᵐ[ρ] H' := hH.aestronglyMeasurable.ae_eq_mk
  set S : Set Y := {y | H' y ≠ 0} with hSdef
  have hS : MeasurableSet S := (hH'm.measurable (measurableSet_singleton 0)).compl
  have hρS : ρ.restrict S = 0 := by
    refine measure_eq_zero_of_integral_mul_polynomial_eq_zero hH.restrict ?_ hΨ hΨinj c hc
      fun P => ?_
    · rw [ae_restrict_iff' hS]
      filter_upwards [hHH'] with y hy hyS
      rw [hy]
      exact hyS
    · rw [setIntegral_eq_integral_of_ae_compl_eq_zero, h P]
      filter_upwards [hHH'] with y hy hyS
      have hy0 : H' y = 0 := by simpa [hSdef] using hyS
      rw [hy, hy0, zero_mul]
  have hS0 : ρ S = 0 := by
    rw [← Measure.restrict_apply_univ, hρS]
    rfl
  have hzero : ∀ᵐ y ∂ρ, H' y = 0 := by
    rw [ae_iff]
    simpa [hSdef] using hS0
  filter_upwards [hHH', hzero] with y h1 h2
  rw [h1, h2]
  rfl

namespace ComplexCompactPicture

variable {n : ℕ}

/-- The inverse of an invertible upper triangular complex matrix is upper triangular. -/
theorem isUpperTriangular_inv {g : Langlands.GeneralLinear n ℂ}
    (h : (g : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular) :
    ((g⁻¹ : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular := by
  have := g.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

/-- For `g = b κ̂(g)` with `κ̂` the unitary Iwasawa factor, `g κ̂(g)⁻¹` is upper triangular. -/
theorem isUpperTriangular_mul_inv_phaseOrthPart (g : Langlands.GeneralLinear n ℂ) :
    ((g * (Unitary.toUnits (phaseOrthPart g))⁻¹ : Langlands.GeneralLinear n ℂ) :
      Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular := by
  obtain ⟨a, u, k, hk, rfl⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  rw [phaseOrthPart_iwasawa a u hk]
  have hk' : Unitary.toUnits (⟨(k : Matrix (Fin n) (Fin n) ℂ), hk⟩ :
      Matrix.unitaryGroup (Fin n) ℂ) = k := Units.ext rfl
  rw [map_mul, hk', mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, Units.val_mul, Units.val_mul,
    Iwasawa.diagonalUnits_val]
  have hP : (((Unitary.toUnits (phaseMatrix a)) : Langlands.GeneralLinear n ℂ) :
      Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular := by
    change ((phaseMatrix a : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular
    rw [phaseMatrix_val]
    exact Matrix.blockTriangular_diagonal _
  exact ((Matrix.blockTriangular_diagonal _).mul u.2.1).mul (isUpperTriangular_inv hP)

/-! ## Row Gram data -/

/-- The row Gram data `κ_{ij} conj(κ_{ik})` of a unitary matrix; they determine each row up to a
phase. -/
def rowGram (κ : Matrix.unitaryGroup (Fin n) ℂ) : Fin n × Fin n × Fin n → ℂ :=
  fun ijk => (κ : Matrix (Fin n) (Fin n) ℂ) ijk.1 ijk.2.1 *
    conj ((κ : Matrix (Fin n) (Fin n) ℂ) ijk.1 ijk.2.2)

theorem continuous_entry (i j : Fin n) :
    Continuous fun κ : Matrix.unitaryGroup (Fin n) ℂ => (κ : Matrix (Fin n) (Fin n) ℂ) i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_rowGram : Continuous (rowGram (n := n)) :=
  continuous_pi fun _ => (continuous_entry _ _).mul
    (Complex.continuous_conj.comp (continuous_entry _ _))

theorem phaseMatrix_mul_apply (a : Fin n → ℂˣ) (κ : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    ((phaseMatrix a * κ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      ((phaseUnit (a i) : ℂˣ) : ℂ) * (κ : Matrix (Fin n) (Fin n) ℂ) i j := by
  change ((phaseMatrix a : Matrix (Fin n) (Fin n) ℂ) * (κ : Matrix (Fin n) (Fin n) ℂ)) i j = _
  rw [phaseMatrix_val, Matrix.diagonal_mul]

theorem rowGram_phaseMatrix_mul (a : Fin n → ℂˣ) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    rowGram (phaseMatrix a * κ) = rowGram κ := by
  funext ijk
  simp only [rowGram, phaseMatrix_mul_apply, map_mul,
    conj_eq_inv_of_norm_eq_one (norm_phaseUnit (a ijk.1))]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (phaseUnit (a ijk.1)).ne_zero, one_mul]

theorem exists_entry_ne_zero (κ : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    ∃ j, (κ : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0 := by
  by_contra! hall
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp κ.2) i) i
  simp [Matrix.mul_apply, Matrix.star_apply, hall] at h

/-- Unitary matrices with the same row Gram data differ by a diagonal phase matrix on the left;
in particular `κ' κ*` is upper triangular. -/
theorem isUpperTriangular_mul_star_of_rowGram_eq {κ κ' : Matrix.unitaryGroup (Fin n) ℂ}
    (h : rowGram κ = rowGram κ') :
    ((κ' : Matrix (Fin n) (Fin n) ℂ) * star (κ : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular := by
  intro i j hji
  have hunit := Matrix.mem_unitaryGroup_iff.mp κ.2
  obtain ⟨k₀, hk₀⟩ := exists_entry_ne_zero κ i
  have hrow (l : Fin n) : (κ' : Matrix (Fin n) (Fin n) ℂ) i l *
      conj ((κ' : Matrix (Fin n) (Fin n) ℂ) i k₀) =
        (κ : Matrix (Fin n) (Fin n) ℂ) i l * conj ((κ : Matrix (Fin n) (Fin n) ℂ) i k₀) :=
    (congrFun h (i, l, k₀)).symm
  have hk₀' : (κ' : Matrix (Fin n) (Fin n) ℂ) i k₀ ≠ 0 := by
    intro h0
    have h2 : (Complex.normSq ((κ : Matrix (Fin n) (Fin n) ℂ) i k₀) : ℂ) = 0 := by
      rw [← Complex.mul_conj, ← hrow k₀, h0, zero_mul]
    exact hk₀ (Complex.normSq_eq_zero.mp (by exact_mod_cast h2))
  have hc : conj ((κ' : Matrix (Fin n) (Fin n) ℂ) i k₀) ≠ 0 := (map_ne_zero _).mpr hk₀'
  obtain ⟨t, ht⟩ : ∃ t : ℂ, ∀ l, (κ' : Matrix (Fin n) (Fin n) ℂ) i l =
      t * (κ : Matrix (Fin n) (Fin n) ℂ) i l :=
    ⟨conj ((κ : Matrix (Fin n) (Fin n) ℂ) i k₀) / conj ((κ' : Matrix (Fin n) (Fin n) ℂ) i k₀),
      fun l => by
        rw [div_mul_eq_mul_div, mul_comm _ ((κ : Matrix (Fin n) (Fin n) ℂ) i l)]
        exact eq_div_of_mul_eq hc (hrow l)⟩
  calc ((κ' : Matrix (Fin n) (Fin n) ℂ) * star (κ : Matrix (Fin n) (Fin n) ℂ)) i j =
      t * ((κ : Matrix (Fin n) (Fin n) ℂ) * star (κ : Matrix (Fin n) (Fin n) ℂ)) i j := by
        simp only [Matrix.mul_apply, Finset.mul_sum, ht, mul_assoc]
    _ = 0 := by rw [hunit, Matrix.one_apply_ne (ne_of_gt (show j < i from hji)), mul_zero]

instance compactSpace_range_rowGram : CompactSpace (Set.range (rowGram (n := n))) :=
  isCompact_iff_compactSpace.mp (isCompact_range continuous_rowGram)

/-- The real and imaginary parts of the row Gram data, as coordinates on their range. -/
def coordinate (i : (Fin n × Fin n × Fin n) × Bool) : C(Set.range (rowGram (n := n)), ℝ) :=
  ⟨fun y => (cond i.2 Complex.im Complex.re) ((y : Fin n × Fin n × Fin n → ℂ) i.1), by
    rcases i with ⟨ijk, _ | _⟩
    · exact Complex.continuous_re.comp ((continuous_apply ijk).comp continuous_subtype_val)
    · exact Complex.continuous_im.comp ((continuous_apply ijk).comp continuous_subtype_val)⟩

theorem coordinate_separates (y y' : Set.range (rowGram (n := n)))
    (h : ∀ i, coordinate i y = coordinate i y') : y = y' :=
  Subtype.ext (funext fun ijk => Complex.ext (h (ijk, false)) (h (ijk, true)))

/-! ## The compact-picture point -/

variable {N : ℕ}

/-- The row Gram data of `κ̂(w⁻¹ n(x))`. -/
def compactPoint (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → ℂ) : Set.range (rowGram (n := N)) :=
  ⟨rowGram (phaseOrthPart ((weylRepresentative ℂ B σ)⁻¹ * inversionRadical ℂ B σ x)),
    Set.mem_range_self _⟩

/-- The cell map `x ↦ w_σ⁻¹ n(x)` is continuous. -/
theorem continuous_weylInv_mul_inversionRadical (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) :
    Continuous fun x : InversionCoordinates B σ → ℂ =>
      (weylRepresentative ℂ B σ)⁻¹ * inversionRadical ℂ B σ x :=
  (continuous_inversionIntegralArgument σ 1).congr fun x => by
    simp only [inversionIntegralArgument, mul_one]

theorem continuous_compactPoint (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) :
    Continuous (compactPoint B σ) :=
  (continuous_rowGram.comp (Langlands.Archimedean.ComplexPrincipalSeriesExtension.continuous_phaseOrthPart.comp
    (continuous_weylInv_mul_inversionRadical B σ))).subtype_mk _

/-- The compact-picture point determines the inversion coordinates. -/
theorem compactPoint_injective (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) :
    Function.Injective (compactPoint B σ) := by
  intro x x' h
  have h' : rowGram (phaseOrthPart ((weylRepresentative ℂ B σ)⁻¹ * inversionRadical ℂ B σ x)) =
      rowGram (phaseOrthPart ((weylRepresentative ℂ B σ)⁻¹ * inversionRadical ℂ B σ x')) :=
    congrArg Subtype.val h
  apply eq_of_isUpperTriangular_weyl_inversionRadical B σ
  generalize (weylRepresentative ℂ B σ)⁻¹ * inversionRadical ℂ B σ x = g at h' ⊢
  generalize (weylRepresentative ℂ B σ)⁻¹ * inversionRadical ℂ B σ x' = g' at h' ⊢
  have hsplit : g * g'⁻¹ = (g * (Unitary.toUnits (phaseOrthPart g))⁻¹) *
      (Unitary.toUnits (phaseOrthPart g) * (Unitary.toUnits (phaseOrthPart g'))⁻¹) *
      (g' * (Unitary.toUnits (phaseOrthPart g'))⁻¹)⁻¹ := by
    group
  rw [hsplit]
  have h3 : ((Unitary.toUnits (phaseOrthPart g) * (Unitary.toUnits (phaseOrthPart g'))⁻¹ :
      Langlands.GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ).IsUpperTriangular := by
    change (((phaseOrthPart g : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
      star ((phaseOrthPart g' : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ)).IsUpperTriangular
    exact isUpperTriangular_mul_star_of_rowGram_eq h'.symm
  have := ((isUpperTriangular_mul_inv_phaseOrthPart g).mul h3).mul
    (isUpperTriangular_inv (isUpperTriangular_mul_inv_phaseOrthPart g'))
  rwa [← Units.val_mul, ← Units.val_mul] at this

/-! ## Row phase monomials -/

/-- The monomial `∏_l κ_{l,c(l)}^{w_l⁺} conj(κ_{l,c(l)})^{w_l⁻}`, one entry from each row,
transforming by `∏_l t_l^{w_l}` under left multiplication by a diagonal phase matrix. -/
def rowPhaseMonomial (w : Fin n → ℤ) (c : Fin n → Fin n) (κ : Matrix.unitaryGroup (Fin n) ℂ) : ℂ :=
  ∏ l, (κ : Matrix (Fin n) (Fin n) ℂ) l (c l) ^ (w l).toNat *
    conj ((κ : Matrix (Fin n) (Fin n) ℂ) l (c l)) ^ (-(w l)).toNat

theorem continuous_rowPhaseMonomial (w : Fin n → ℤ) (c : Fin n → Fin n) :
    Continuous (rowPhaseMonomial w c) :=
  continuous_finsetProd _ fun _ _ => ((continuous_entry _ _).pow _).mul
    ((Complex.continuous_conj.comp (continuous_entry _ _)).pow _)

theorem isTranslateFinite_rowPhaseMonomial (w : Fin n → ℤ) (c : Fin n → Fin n) :
    IsTranslateFinite (rowPhaseMonomial w c) := by
  unfold rowPhaseMonomial
  exact isTranslateFinite_prod Finset.univ (fun (l : Fin n) (κ : Matrix.unitaryGroup (Fin n) ℂ) =>
    (κ : Matrix (Fin n) (Fin n) ℂ) l (c l) ^ (w l).toNat *
      conj ((κ : Matrix (Fin n) (Fin n) ℂ) l (c l)) ^ (-(w l)).toNat) fun l _ =>
    isTranslateFinite_mul (isTranslateFinite_pow (isTranslateFinite_entry l (c l)) _)
      (isTranslateFinite_pow (isTranslateFinite_conj_entry l (c l)) _)

theorem rowPhaseMonomial_phaseMatrix (w : Fin n → ℤ) (c : Fin n → Fin n) (a : Fin n → ℂˣ)
    (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    rowPhaseMonomial w c (phaseMatrix a * κ) =
      (∏ l, ((phaseUnit (a l) : ℂˣ) : ℂ) ^ w l) * rowPhaseMonomial w c κ := by
  rw [rowPhaseMonomial, rowPhaseMonomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hu : conj ((phaseUnit (a l) : ℂˣ) : ℂ) = ((phaseUnit (a l) : ℂˣ) : ℂ)⁻¹ :=
    conj_eq_inv_of_norm_eq_one (norm_phaseUnit (a l))
  have hkey := pow_mul_inv_pow_eq_zpow (phaseUnit (a l)).ne_zero (w l) 0
  simp only [add_zero] at hkey
  rw [phaseMatrix_mul_apply, map_mul, mul_pow, mul_pow, hu, ← hkey]
  ring

theorem exists_rowPhaseMonomial_ne_zero (w : Fin n → ℤ) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ c, rowPhaseMonomial w c κ ≠ 0 := by
  choose c hc using exists_entry_ne_zero κ
  exact ⟨c, Finset.prod_ne_zero_iff.mpr fun l _ =>
    mul_ne_zero (pow_ne_zero _ (hc l)) (pow_ne_zero _ ((map_ne_zero _).mpr (hc l)))⟩

/-- The row phase monomials have no common zero on the compact group `U(n)`, hence a uniform
positive lower bound for the sum of their absolute values. -/
theorem exists_pos_le_sum_norm_rowPhaseMonomial (w : Fin n → ℤ) :
    ∃ δ > 0, ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      δ ≤ ∑ c : Fin n → Fin n, ‖rowPhaseMonomial w c κ‖ := by
  have hcont : Continuous fun κ : Matrix.unitaryGroup (Fin n) ℂ =>
      ∑ c : Fin n → Fin n, ‖rowPhaseMonomial w c κ‖ :=
    continuous_finsetSum _ fun c _ => (continuous_rowPhaseMonomial w c).norm
  obtain ⟨κ₀, -, hκ₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨c, hc⟩ := exists_rowPhaseMonomial_ne_zero w κ₀
  refine ⟨_, lt_of_lt_of_le (norm_pos_iff.mpr hc)
    (Finset.single_le_sum (f := fun c => ‖rowPhaseMonomial w c κ₀‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ c)),
    fun κ => isMinOn_iff.mp hκ₀ κ (Set.mem_univ κ)⟩

/-! ## Polynomials in the row Gram coordinates -/

theorem isTranslateFinite_congr {f g : Matrix.unitaryGroup (Fin n) ℂ → ℂ}
    (hf : IsTranslateFinite f) (h : ∀ κ, f κ = g κ) : IsTranslateFinite g :=
  (funext h : f = g) ▸ hf

theorem isTranslateFinite_coordinate (i : (Fin n × Fin n × Fin n) × Bool) :
    IsTranslateFinite fun κ : Matrix.unitaryGroup (Fin n) ℂ =>
      ((coordinate i ⟨rowGram κ, Set.mem_range_self κ⟩ : ℝ) : ℂ) := by
  obtain ⟨⟨a, b, b'⟩, t⟩ := i
  have hz := isTranslateFinite_mul (isTranslateFinite_entry a b) (isTranslateFinite_conj_entry a b')
  have hzc := isTranslateFinite_mul (isTranslateFinite_conj_entry a b) (isTranslateFinite_entry a b')
  cases t
  · refine isTranslateFinite_congr (isTranslateFinite_mul (isTranslateFinite_add hz hzc)
      (isTranslateFinite_const (1 / 2 : ℂ))) fun κ => ?_
    change _ = (((κ : Matrix (Fin n) (Fin n) ℂ) a b *
      conj ((κ : Matrix (Fin n) (Fin n) ℂ) a b')).re : ℂ)
    rw [Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
    ring
  · refine isTranslateFinite_congr (isTranslateFinite_mul (isTranslateFinite_add hz
      (isTranslateFinite_mul (isTranslateFinite_const (-1 : ℂ)) hzc))
      (isTranslateFinite_const (1 / (2 * Complex.I)))) fun κ => ?_
    change _ = (((κ : Matrix (Fin n) (Fin n) ℂ) a b *
      conj ((κ : Matrix (Fin n) (Fin n) ℂ) a b')).im : ℂ)
    rw [Complex.im_eq_sub_conj, map_mul, Complex.conj_conj]
    ring

/-- A polynomial in the real row Gram coordinates, as a function on `U(n)`. -/
def gramPolynomial (P : MvPolynomial ((Fin n × Fin n × Fin n) × Bool) ℂ)
    (κ : Matrix.unitaryGroup (Fin n) ℂ) : ℂ :=
  MvPolynomial.eval (fun i => (coordinate i ⟨rowGram κ, Set.mem_range_self κ⟩ : ℂ)) P

theorem continuous_gramPolynomial (P : MvPolynomial ((Fin n × Fin n × Fin n) × Bool) ℂ) :
    Continuous (gramPolynomial P) :=
  (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => Complex.continuous_ofReal.comp
    ((coordinate i).continuous.comp (continuous_rowGram.subtype_mk _)))

theorem isTranslateFinite_gramPolynomial (P : MvPolynomial ((Fin n × Fin n × Fin n) × Bool) ℂ) :
    IsTranslateFinite (gramPolynomial P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact isTranslateFinite_congr (isTranslateFinite_const a)
      fun κ => by simp [gramPolynomial]
  | add p q hp hq =>
    exact isTranslateFinite_congr (isTranslateFinite_add hp hq)
      fun κ => by simp [gramPolynomial]
  | mul_X p i hp =>
    exact isTranslateFinite_congr (isTranslateFinite_mul hp (isTranslateFinite_coordinate i))
      fun κ => by simp [gramPolynomial]

theorem gramPolynomial_phaseMatrix (P : MvPolynomial ((Fin n × Fin n × Fin n) × Bool) ℂ)
    (a : Fin n → ℂˣ) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    gramPolynomial P (phaseMatrix a * κ) = gramPolynomial P κ := by
  have h : (⟨rowGram (phaseMatrix a * κ), Set.mem_range_self _⟩ : Set.range (rowGram (n := n))) =
      ⟨rowGram κ, Set.mem_range_self κ⟩ := Subtype.ext (rowGram_phaseMatrix_mul a κ)
  simp only [gramPolynomial, h]

end ComplexCompactPicture

open ComplexCompactPicture

variable {n : ℕ}

private theorem complexTwisted_apply (d : Fin n → ComplexCharacterData) (s : Fin n → ℂ)
    (l : Fin n) (a : ℂˣ) :
    singletonTwistedCharacter (complexSingletonChar d) s l.val a =
      ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s l * (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (d l).weight *
        (‖(a : ℂ)‖ : ℂ) ^ (2 * (d l).exponent)) := by
  have hd : Matrix.GeneralLinearGroup.det (GeneralLinear.scalar a : Langlands.GeneralLinear 1 ℂ) = a := by
    simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
  simp only [singletonTwistedCharacter, dite_eq_left l.isLt, singletonCoordinateWeight,
    Pi.zero_apply, add_zero, complexSingletonChar, MonoidHom.comp_apply,
    ContinuousMonoidHom.coe_toMonoidHom, normalizedAbsUnits_apply, Complex.finrank_real_complex]
  change ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s l *
      ((d l).character (Matrix.GeneralLinearGroup.det (GeneralLinear.scalar a)) : ℂ) = _
  rw [hd, (d l).character_eq]

private theorem complexTwisted_phase (d : Fin n → ComplexCharacterData) (s : Fin n → ℂ)
    (l : Fin n) (z : ℂˣ) :
    singletonTwistedCharacter (complexSingletonChar d) s l.val (phaseUnit z) =
      ((phaseUnit z : ℂˣ) : ℂ) ^ (d l).weight := by
  rw [complexTwisted_apply, norm_phaseUnit]
  simp

private theorem complexTwisted_eq (d : Fin n → ComplexCharacterData) (s : Fin n → ℂ)
    (k : ℕ) (z : ℂˣ) :
    singletonTwistedCharacter (complexSingletonChar d) s k z =
      singletonTwistedCharacter (complexSingletonChar d) s k (phaseUnit z) *
        ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (if h : k < n then (d ⟨k, h⟩).exponent + s ⟨k, h⟩ else 0) := by
  by_cases hk : k < n
  · let l : Fin n := ⟨k, hk⟩
    rw [dite_eq_left hk]
    change singletonTwistedCharacter (complexSingletonChar d) s l.val z =
      singletonTwistedCharacter (complexSingletonChar d) s l.val (phaseUnit z) * _
    have hpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    have hpow : (‖(z : ℂ)‖ : ℂ) ^ (2 * (d l).exponent) =
        ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (d l).exponent := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hpos 2).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log (pow_pos hpos 2).le, ← Complex.ofReal_log hpos.le, Real.log_pow]
      push_cast
      congr 1
      ring
    rw [complexTwisted_phase, complexTwisted_apply, phaseUnit_val, hpow,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (pow_pos hpos 2).ne')]
    ring
  · simp [singletonTwistedCharacter, hk]

/-- **Nonvanishing of the complex singleton intertwining integrals.** For singleton blocks of
complex characters, an intertwining map given by a convergent defining integral is nonzero. -/
theorem complex_singleton_intertwiningIntegral_ne_zero
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (complexSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space)
    {μ : AdditiveHaarMeasure ℂ} {σ : Equiv.Perm (Fin (singletons n).length)} {s : Fin n → ℂ}
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) : A ≠ 0 := by
  classical
  let e (k : ℕ) := if h : k < n then (d ⟨k, h⟩).exponent + s ⟨k, h⟩ else 0
  let s' := GramFormula.shiftedExponent n e
  let w : Fin n → ℤ := fun l => (d l).weight
  have hphaseChar (a : Fin n → ℂˣ) :
      principalSeriesCharacter ℂ n (singletonTwistedCharacter (complexSingletonChar d) s)
        (fun i => phaseUnit (a i)) = ∏ l, ((phaseUnit (a l) : ℂˣ) : ℂ) ^ w l := by
    rw [principalSeriesCharacter_phase]
    exact Finset.prod_congr rfl fun l _ => complexTwisted_phase d s l (a l)
  have hmem : ∀ φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ, Continuous φ → IsTranslateFinite φ →
      (∀ (a : Fin n → ℂˣ) κ, φ (phaseMatrix a * κ) =
        (∏ l, ((phaseUnit (a l) : ℂˣ) : ℂ) ^ w l) * φ κ) →
      extension s' φ ∈ inducedKFinite π s := by
    intro φ hc hfin hφ
    rw [inducedKFinite_singletons_eq_principalSeries (complexSingletonChar d) hχ hχmem]
    exact extension_mem_kFiniteFunctions e (complexTwisted_eq d s) hc hfin
      fun a κ => by rw [hφ, hphaseChar]
  have htest : ∀ (c : Fin n → Fin n) (P : MvPolynomial ((Fin n × Fin n × Fin n) × Bool) ℂ),
      extension s' (fun κ => rowPhaseMonomial w c κ * gramPolynomial P κ) ∈ inducedKFinite π s :=
    fun c P => hmem _ ((continuous_rowPhaseMonomial w c).mul (continuous_gramPolynomial P))
      (isTranslateFinite_mul (isTranslateFinite_rowPhaseMonomial w c)
        (isTranslateFinite_gramPolynomial P))
      fun a κ => by rw [rowPhaseMonomial_phaseMatrix, gramPolynomial_phaseMatrix, mul_assoc]
  have hrowmem : ∀ c : Fin n → Fin n, extension s' (rowPhaseMonomial w c) ∈ inducedKFinite π s :=
    fun c => hmem _ (continuous_rowPhaseMonomial w c) (isTranslateFinite_rowPhaseMonomial w c)
      (rowPhaseMonomial_phaseMatrix w c)
  let ν : Measure (InversionCoordinates (singletons n) σ → ℂ) := Measure.pi fun _ => μ.measure
  let G : (InversionCoordinates (singletons n) σ → ℂ) → Langlands.GeneralLinear n ℂ :=
    fun x => (weylRepresentative ℂ (singletons n) σ)⁻¹ * inversionRadical ℂ (singletons n) σ x
  have hG : Continuous G := continuous_weylInv_mul_inversionRadical (singletons n) σ
  have hfactor : ∀ (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ) g,
      extension s' φ g = extension s' (fun _ => 1) g * φ (phaseOrthPart g) := by
    intro φ g
    simp only [extension, mul_one]
  -- The common factor `W` of the compact picture.
  let W : (InversionCoordinates (singletons n) σ → ℂ) → ℂ := fun x => extension s' (fun _ => 1) (G x)
  have hWcont : Continuous W :=
    (contMDiff_extension s' (φ := fun _ => 1) (P := 1) fun κ => by simp).continuous.comp hG
  have hW0 : ∀ g : Langlands.GeneralLinear n ℂ, extension s' (fun _ => 1) g ≠ 0 := by
    intro g
    obtain ⟨a, u, k, hk, rfl⟩ :=
      ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
    rw [extension_iwasawa s' _ a u hk, mul_one]
    refine Finset.prod_ne_zero_iff.mpr fun l _ h0 => ?_
    have hb : ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr (a l).ne_zero) 2).ne'
    exact hb ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_le_sum_norm_rowPhaseMonomial w
  have hWint : Integrable W ν := by
    have hrow : ∀ c : Fin n → Fin n,
        Integrable (fun x => extension s' (rowPhaseMonomial w c) (G x)) ν := by
      intro c
      simpa only [mul_one] using (hA ⟨_, hrowmem c⟩ 1).1
    refine ((integrable_finsetSum Finset.univ fun c _ => (hrow c).norm).const_mul δ⁻¹).mono'
      hWcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hsum : ∑ c : Fin n → Fin n, ‖extension s' (rowPhaseMonomial w c) (G x)‖ =
        ‖W x‖ * ∑ c : Fin n → Fin n, ‖rowPhaseMonomial w c (phaseOrthPart (G x))‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hfactor, norm_mul]
    change ‖W x‖ ≤ δ⁻¹ * ∑ c : Fin n → Fin n, ‖extension s' (rowPhaseMonomial w c) (G x)‖
    rw [hsum, le_inv_mul_iff₀ hδpos]
    calc δ * ‖W x‖ ≤ (∑ c : Fin n → Fin n, ‖rowPhaseMonomial w c (phaseOrthPart (G x))‖) *
          ‖W x‖ := mul_le_mul_of_nonneg_right (hδ _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  intro hzero
  have hint0 : ∀ (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ)
      (hφ : extension s' φ ∈ inducedKFinite π s), ∫ x, extension s' φ (G x) ∂ν = 0 := by
    intro φ hφ
    have h := (hA ⟨_, hφ⟩ 1).2
    rw [hzero] at h
    simpa using h
  have hHc : ∀ c : Fin n → Fin n,
      (fun x => W x * rowPhaseMonomial w c (phaseOrthPart (G x))) =ᵐ[ν] 0 := by
    intro c
    let Q : C(Matrix.unitaryGroup (Fin n) ℂ, ℂ) := ⟨rowPhaseMonomial w c,
      continuous_rowPhaseMonomial w c⟩
    have hHint : Integrable (fun x => W x * rowPhaseMonomial w c (phaseOrthPart (G x))) ν :=
      hWint.mul_bdd (Q.continuous.comp (Langlands.Archimedean.ComplexPrincipalSeriesExtension.continuous_phaseOrthPart.comp hG)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => Q.norm_coe_le_norm _)
    refine ae_eq_zero_of_integral_mul_polynomial_eq_zero hHint
      (continuous_compactPoint (singletons n) σ) (compactPoint_injective (singletons n) σ)
      coordinate coordinate_separates fun P => ?_
    rw [← hint0 _ (htest c P)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change W x * rowPhaseMonomial w c (phaseOrthPart (G x)) *
      gramPolynomial P (phaseOrthPart (G x)) = extension s' _ (G x)
    rw [hfactor _ (G x), mul_assoc]
  have hall : ∀ᵐ x ∂ν, ∀ c : Fin n → Fin n,
      W x * rowPhaseMonomial w c (phaseOrthPart (G x)) = 0 := ae_all_iff.mpr hHc
  have hfalse : ∀ᵐ x ∂ν, False := hall.mono fun x hx => by
    have hsum : ∑ c : Fin n → Fin n, ‖rowPhaseMonomial w c (phaseOrthPart (G x))‖ = 0 :=
      Finset.sum_eq_zero fun c _ => by
        rcases mul_eq_zero.mp (hx c) with h | h
        · exact absurd h (hW0 _)
        · rw [h, norm_zero]
    linarith [hδ (phaseOrthPart (G x))]
  have hν0 : ν = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse)
  exact IsOpen.measure_ne_zero ν isOpen_univ Set.univ_nonempty (by rw [hν0]; rfl)

/-- On the strict inversion cone `Re(s_i - s_j + e_i - e_j) > 0`, the complex singleton
intertwining operator has an unnormalized presentation that is regular with nonzero value. -/
theorem exists_complex_singleton_presentation_regular_ne_zero (μ : AdditiveHaarMeasure ℂ)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsUnnormalizedPresentation μ σ π P ∧
      ∀ s : Fin n → ℂ, (∀ ij ∈ permutationInversions n σ,
        0 < (s ij.1 - s ij.2 + (d ij.1).exponent - (d ij.2).exponent).re) →
          P.IsRegularAt s ∧ P.value s ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_complex_singleton_strictConePresentation μ d hadm hχ hχmem σ
  refine ⟨P, hP.isUnnormalizedPresentation, fun s hs => ?_⟩
  obtain ⟨hreg, hint⟩ := hP s hs
  exact ⟨hreg, complex_singleton_intertwiningIntegral_ne_zero d hχ hχmem hint⟩

end Langlands.NormalizedIntertwining.Archimedean
