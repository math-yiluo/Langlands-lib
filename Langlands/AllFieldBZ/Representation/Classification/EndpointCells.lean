import Langlands.AllFieldBZ.Representation.Classification.EndpointUpper

/-! # Square summation of coefficients in the strict chamber

This adapts the covering and summation arguments of `ProductLeviTemperedSufficiencyProof`
and `ProductLeviSquareIntegrableSufficiencyProof` to one general linear group. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint

open Langlands.GeneralLinear

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

open scoped ENNReal NNReal
open Langlands.GeneralLinear.CartanQuotient (Normalized shift)
variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The nonnegative lattice parametrizes a cover of the central quotient. -/
theorem exists_cell (hn : 0 < n) (g : GeneralLinear n F.Carrier) :
    letI := T.topology
    ∃ m : Fin (n - 1) → ℕ, ∃ k₁ ∈ integral T n, ∃ k₂ ∈ integral T n,
      (QuotientGroup.mk g : GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) =
        QuotientGroup.mk (k₁ * representative T (lattice (n := n) m) * k₂) := by
  let := T.topology
  obtain ⟨lam, hlam, k₁, hk₁, k₂, hk₂, hg⟩ := Cartan.exists_cartan (isUniformizingElement T) n g
  let last : Fin n := ⟨n - 1, by omega⟩
  let c := lam last
  let lam' := shift lam (-c)
  have hnorm : Normalized lam' := by
    refine ⟨?_, ?_, last, ?_⟩
    · intro x y hxy
      simp only [lam', shift]
      linarith [hlam hxy]
    · intro i
      have hi : i ≤ last := by change i.val ≤ n - 1; omega
      simp only [lam', shift, c]
      linarith [hlam hi]
    · simp [lam', shift, c]
  obtain ⟨m, hm⟩ := lattice_surj lam' hnorm
  refine ⟨m, k₁, hk₁, k₂, hk₂, ?_⟩
  rw [hm]
  let z := GeneralLinear.scalarToCenter (n := n) (LocalFactor.LocalAbelian.uniformizerUnit T ^ c)
  have hgz : g = z.val * (k₁ * representative T lam' * k₂) := by
    have hshift : lam = shift lam' c := by funext i; simp [lam', shift]
    have hrep : Iwasawa.torus (LocalFactor.LocalAbelian.uniformizerUnit T) lam =
        z.val * representative T lam' := by
      change representative T lam = _
      rw [hshift]
      exact representative_shift T lam' c
    rw [hg, hrep]
    have hcomm := Subgroup.mem_center_iff.mp z.property k₁
    rw [← mul_assoc k₁, hcomm, mul_assoc, mul_assoc, mul_assoc]
  rw [hgz, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z.val).mpr z.property, one_mul]

/-- The actual Cartan cell of an exponent tuple in the central quotient. -/
def cellQ (lam : Fin n → ℤ) :
    Set (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) :=
  letI := T.topology
  {q | ∃ k₁ ∈ integral T n, ∃ k₂ ∈ integral T n,
    q = QuotientGroup.mk (k₁ * representative T lam * k₂)}

/-- The Cartan cell of an antidominant tuple is covered by boundedly many left
translates of the image of the integral subgroup, up to the inverse radial weight. -/
theorem measure_cellQ_le :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∃ cc : ℝ, 0 ≤ cc ∧
      ∀ [MeasurableSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
        [BorelSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
        (μ : MeasureTheory.Measure (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)))
        [μ.IsHaarMeasure] (lam : Fin n → ℤ), Antitone lam →
        μ (cellQ T (n := n) lam) ≤
          ENNReal.ofReal (cc * (delta T lam)⁻¹) *
            μ (QuotientGroup.mk '' (integral T n : Set (GeneralLinear n F.Carrier))) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  classical
  obtain ⟨cc, hcc⟩ := cartanCellCount F T n
  have hcc0 : 0 ≤ cc := by
    obtain ⟨R, hR, -⟩ := hcc 0 antitone_const
    have hd : 0 < (delta T (0 : Fin n → ℤ))⁻¹ := inv_pos.mpr (delta_pos T _)
    by_contra! h
    exact (not_lt_of_ge ((Nat.cast_nonneg R.card).trans hR)) (mul_neg_of_neg_of_pos h hd)
  refine ⟨cc, hcc0, fun μ _ lam hlam => ?_⟩
  obtain ⟨R, hRcard, hRcover⟩ := hcc lam hlam
  let S0 : Set (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) :=
    QuotientGroup.mk '' (integral T n : Set (GeneralLinear n F.Carrier))
  have hcover : cellQ T (n := n) lam ⊆ ⋃ r ∈ R,
      (fun q => (QuotientGroup.mk (r * representative T lam) :
        GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) * q) '' S0 := by
    rintro q ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    obtain ⟨r, hr, k, hk, heq⟩ := hRcover k₁ hk₁ k₂ hk₂
    refine Set.mem_biUnion (x := r) hr ⟨QuotientGroup.mk k, ⟨k, hk, rfl⟩, ?_⟩
    change QuotientGroup.mk _ * QuotientGroup.mk _ = QuotientGroup.mk _
    rw [← QuotientGroup.mk_mul, heq]
  have htrans : ∀ r : GeneralLinear n F.Carrier,
      μ ((fun q => (QuotientGroup.mk (r * representative T lam) :
        GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) * q) '' S0) = μ S0 := by
    intro r
    rw [Set.image_mul_left, MeasureTheory.measure_preimage_mul]
  calc μ (cellQ T (n := n) lam)
      ≤ μ (⋃ r ∈ R, (fun q => (QuotientGroup.mk (r * representative T lam) :
          GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) * q) '' S0) :=
        MeasureTheory.measure_mono hcover
    _ ≤ ∑ r ∈ R, μ ((fun q => (QuotientGroup.mk (r * representative T lam) :
          GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) * q) '' S0) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ = (R.card : ℝ≥0∞) * μ S0 := by
        simp only [htrans, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (cc * (delta T lam)⁻¹) * μ S0 := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hRcard

theorem measure_image_integral_lt_top :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [MeasurableSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      [BorelSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      (μ : MeasureTheory.Measure (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)))
      [μ.IsHaarMeasure],
      μ (QuotientGroup.mk '' (integral T n : Set (GeneralLinear n F.Carrier))) < ⊤ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro _ _ μ _
  exact ((isCompact_integral T n).image QuotientGroup.continuous_mk).measure_lt_top

/-- Strict bounds and a unitary central character imply square-integrability. -/
theorem memLp_two_of_strict (hn : 0 < n) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [MeasurableSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      [BorelSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      (μ : MeasureTheory.Measure (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)))
      [μ.IsHaarMeasure] (ρ : Representation ℂ (GeneralLinear n F.Carrier) V),
      ∀ hadm : IsAdmissible ρ, Strict T ρ hadm.1 →
      ∀ (c : UnitaryCentralCharacter ρ) (ℓ : SmoothDual ρ) (v : V),
        MeasureTheory.MemLp (c.coefficientNorm (ℓ : Module.Dual ℂ V) v) 2 μ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro _ _ μ _ ρ hadm hstrict c ℓ v
  classical
  obtain ⟨ε, hε, cb, hcb⟩ := strict_cell_coefficient_bound T ρ hadm hstrict ℓ v
  obtain ⟨cc, hcc0, hcc⟩ := measure_cellQ_le T (n := n)
  set P : ℝ := 2 with hPdef
  have hP : 0 < P := by norm_num
  let w : Fin (n - 1) → ℝ := fun s => weight T (n := n) s
  have hw0 : ∀ s, 0 < w s := fun s => weight_pos T (n := n) s
  have hw1 : ∀ s, w s < 1 := fun s => weight_lt_one T (n := n) s
  let y : Fin (n - 1) → ℝ := fun s => w s ^ ((1 : ℝ) / 2 + ε)
  have hy0 : ∀ s, 0 ≤ y s := fun s => Real.rpow_nonneg (hw0 s).le _
  let x : Fin (n - 1) → ℝ := fun s => y s ^ P * (w s)⁻¹
  have hx0 : ∀ s, 0 ≤ x s := fun s =>
    mul_nonneg (Real.rpow_nonneg (hy0 s) _) (inv_nonneg.mpr (hw0 s).le)
  have hx1 : ∀ s, x s < 1 := by
    intro s
    have hκ : ((1 : ℝ) / 2 + ε) * P + -1 = 2 * ε := by
      rw [hPdef]
      ring
    have hxs : x s = w s ^ (((1 : ℝ) / 2 + ε) * P + -1) := by
      simp only [x, y]
      rw [Real.rpow_add (hw0 s) (((1 : ℝ) / 2 + ε) * P) (-1), Real.rpow_mul (hw0 s).le,
        Real.rpow_neg_one]
    rw [hxs, hκ]
    exact Real.rpow_lt_one (hw0 s).le (hw1 s) (by positivity)
  let b : (Fin (n - 1) → ℕ) → ℝ≥0∞ := fun m => ENNReal.ofReal (|cb| * ∏ s, y s ^ m s)
  let S0 : Set (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) :=
    QuotientGroup.mk '' (integral T n : Set (GeneralLinear n F.Carrier))
  have hS0 : μ S0 < ⊤ := measure_image_integral_lt_top T μ
  have hp0 : ENNReal.ofReal P ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hP
  have hmeas := c.aestronglyMeasurable_coefficientNorm (ℓ : Module.Dual ℂ V) v (hadm.1 v) μ
  have hcover : (⋃ m, cellQ T (n := n) (lattice (n := n) m)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Set.mem_iUnion.mpr (exists_cell T hn g)
  have hbound : ∀ m q, q ∈ cellQ T (n := n) (lattice (n := n) m) →
      ‖c.coefficientNorm (ℓ : Module.Dual ℂ V) v q‖ₑ ≤ b m := by
    rintro m q ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    rw [Real.enorm_of_nonneg (c.coefficientNorm_nonneg _ _ _),
      UnitaryCentralCharacter.coefficientNorm_mk]
    apply ENNReal.ofReal_le_ofReal
    have h := hcb m k₁ hk₁ k₂ hk₂
    have hprod : delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) =
        ∏ s, y s ^ m s := by
      rw [delta_lattice, ← Real.finsetProd_rpow _ _
          (fun s _ => pow_nonneg (weight_pos T (n := n) s).le _)]
      apply Finset.prod_congr rfl
      intro s _
      exact (Real.rpow_pow_comm (weight_pos T (n := n) s).le _ _).symm
    rw [hprod] at h
    calc _ ≤ cb * ∏ s, y s ^ m s := h
      _ ≤ |cb| * ∏ s, y s ^ m s :=
        mul_le_mul_of_nonneg_right (le_abs_self _)
          (Finset.prod_nonneg fun s _ => pow_nonneg (hy0 s) _)
  have halg : ∀ m : Fin (n - 1) → ℕ,
      (|cb| * ∏ s, y s ^ m s) ^ P *
          cc * (delta T (lattice (n := n) m))⁻¹ =
        (|cb| ^ P * cc) * ∏ s, x s ^ m s := by
    intro m
    rw [Real.mul_rpow (abs_nonneg _) (Finset.prod_nonneg fun s _ => pow_nonneg (hy0 s) _),
      ← Real.finsetProd_rpow _ _ (fun s _ => pow_nonneg (hy0 s) _), delta_lattice, ← Finset.prod_inv_distrib]
    have h1 : ∏ s, (y s ^ m s) ^ P = ∏ s, (y s ^ P) ^ m s :=
      Finset.prod_congr rfl fun s _ => (Real.rpow_pow_comm (hy0 s) _ _).symm
    have h2 : ∏ s, x s ^ m s = (∏ s, (y s ^ P) ^ m s) * ∏ s, (weight T (n := n) s ^ m s)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro s _
      simp only [x, w]
      rw [mul_pow, inv_pow]
    rw [h1, h2]
    ring
  have hterm : ∀ m : Fin (n - 1) → ℕ,
      b m ^ (ENNReal.ofReal P).toReal * μ (cellQ T (n := n) (lattice (n := n) m)) ≤
        (ENNReal.ofReal (|cb| ^ P * cc) * μ S0) * ENNReal.ofReal (∏ s, x s ^ m s) := by
    intro m
    rw [ENNReal.toReal_ofReal hP.le]
    have hμ := hcc μ (lattice (n := n) m) (antitone_sum_step (n := n) m Finset.univ)
    have hnn1 : 0 ≤ |cb| * ∏ s, y s ^ m s :=
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun s _ => pow_nonneg (hy0 s) _)
    calc b m ^ P * μ (cellQ T (n := n) (lattice (n := n) m))
        ≤ b m ^ P * (ENNReal.ofReal
            (cc * (delta T (lattice (n := n) m))⁻¹) * μ S0) := by
          gcongr
      _ = ENNReal.ofReal ((|cb| * ∏ s, y s ^ m s) ^ P *
            cc * (delta T (lattice (n := n) m))⁻¹) * μ S0 := by
          simp only [b]
          rw [ENNReal.ofReal_rpow_of_nonneg hnn1 hP.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn1 _), mul_assoc _ cc]
      _ = (ENNReal.ofReal (|cb| ^ P * cc) * μ S0) *
            ENNReal.ofReal (∏ s, x s ^ m s) := by
          rw [halg, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            hcc0)]
          ring
  have hlattice : (∑' m : Fin (n - 1) → ℕ, ENNReal.ofReal (∏ s, x s ^ m s)) < ⊤ := by
    have h := finiteNatLatticeENNRealSummability (Fin (n - 1)) x hx0 hx1 0 le_rfl
    simpa only [Real.rpow_eq_pow, Real.rpow_zero, one_mul] using h
  have hsum : (∑' m, b m ^ (ENNReal.ofReal P).toReal * μ (cellQ T (n := n) (lattice (n := n) m))) < ⊤ := by
    calc (∑' m, b m ^ (ENNReal.ofReal P).toReal * μ (cellQ T (n := n) (lattice (n := n) m)))
        ≤ ∑' m : Fin (n - 1) → ℕ, (ENNReal.ofReal (|cb| ^ P * cc) * μ S0) *
            ENNReal.ofReal (∏ s, x s ^ m s) := ENNReal.tsum_le_tsum hterm
      _ = (ENNReal.ofReal (|cb| ^ P * cc) * μ S0) *
            ∑' m : Fin (n - 1) → ℕ, ENNReal.ofReal (∏ s, x s ^ m s) := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS0) hlattice
  have hLp := countableCellLpUpper _ (Fin (n - 1) → ℕ) μ _ (ENNReal.ofReal P) hp0
    ENNReal.ofReal_ne_top hmeas (fun m => cellQ T (n := n) (lattice (n := n) m)) hcover b hbound hsum
  have hP2 : ENNReal.ofReal P = 2 := by
    rw [hPdef, ENNReal.ofReal_ofNat]
  rwa [hP2] at hLp


end Langlands.AllFieldBZ.Endpoint
