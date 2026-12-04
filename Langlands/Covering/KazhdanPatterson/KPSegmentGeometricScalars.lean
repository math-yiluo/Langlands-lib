import Langlands.Covering.KazhdanPatterson.KPSegmentScalarEigenvalues

/-! # Geometric scalar eigenvalues of the members of a segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] [Countable A]
  {G : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r : ℕ, LocalSplitData (projection (G r))}
  {ε : FaithfulCoefficientCharacter A}

/-- In a segment of positive step, the lift of a scalar of absolute value below one, raised to
the coefficient exponent, acts on the `j`th member by `α * β ^ j` for a nonzero `α` and a real
`0 < β < 1`. -/
theorem KPSegment.exists_geometric_scalarPower_eigenvalues
    (Δ : KPSegment.{uF, uA, uV} G D ε) (e : ℕ) (he : e ≠ 0)
    (hexp : ∀ a : A, a ^ e = 1) (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (hstep : 0 < Δ.exponent)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) :
    ∃ (α : ℂ) (β : ℝ), α ≠ 0 ∧ 0 < β ∧ β < 1 ∧
      letI := (D Δ.rank).topology
      ∀ (j : ℕ) (v : (Δ.member j).obj),
        (Δ.member j).obj.representation (coverScalarPower (G Δ.rank) e a) v =
          (α * (β : ℂ) ^ j) • v := by
  let : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  obtain ⟨χ, hχ⟩ :=
    exists_centralCharacter_of_irreducible_localCover (G Δ.rank) (D Δ.rank) Δ.base.obj hbase
  let s : Subgroup.center (G Δ.rank).Extension :=
    ⟨coverScalarPower (G Δ.rank) e a, coverScalarPower_mem_center (G Δ.rank) e hexp a⟩
  let x := LocalField.residueNormalizedAbsoluteValue F (determinant (projection (G Δ.rank) s) : F)
  have hx : x = (LocalField.residueNormalizedAbsoluteValue F (a : F) ^ e) ^ Δ.rank := by
    change LocalField.residueNormalizedAbsoluteValue F
      (determinant (projection (G Δ.rank) (coverScalarPower (G Δ.rank) e a)) : F) = _
    rw [projection_coverScalarPower, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, AbsoluteValue.map_pow,
      AbsoluteValue.map_pow]
  have ha₀ : 0 < LocalField.residueNormalizedAbsoluteValue F (a : F) :=
    (LocalField.residueNormalizedAbsoluteValue F).pos_iff.mpr (Units.ne_zero a)
  have hx₀ : 0 < x := by rw [hx]; positivity
  have hx₁ : x < 1 := by
    rw [hx]
    exact pow_lt_one₀ (pow_nonneg ha₀.le _) (pow_lt_one₀ ha₀.le ha he) Δ.rank_pos.ne'
  let β : ℝ := x ^ Δ.exponent
  let α : ℂ := (χ s : ℂ) * ((x ^ (Δ.exponent * (Δ.start : ℝ)) : ℝ) : ℂ)
  have hβ₀ : 0 < β := Real.rpow_pos_of_pos hx₀ _
  have hβ₁ : β < 1 := Real.rpow_lt_one hx₀.le hx₁ hstep
  refine ⟨α, β, mul_ne_zero (Units.ne_zero (χ s))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx₀ _).ne'), hβ₀, hβ₁, ?_⟩
  change ∀ (j : ℕ) (v : Δ.base.obj),
    (kpRealPowerCharacter (projection (G Δ.rank)) (Δ.exponent * ((Δ.start : ℝ) + j)) s : ℂ) •
      Δ.base.obj.representation s v = (α * (β : ℂ) ^ j) • v
  intro j v
  rw [hχ s v, smul_smul, coe_kpRealPowerCharacter]
  congr 1
  change ((x ^ (Δ.exponent * ((Δ.start : ℝ) + j)) : ℝ) : ℂ) * (χ s : ℂ) =
    (χ s : ℂ) * ((x ^ (Δ.exponent * (Δ.start : ℝ)) : ℝ) : ℂ) * ((x ^ Δ.exponent : ℝ) : ℂ) ^ j
  have hsplit : x ^ (Δ.exponent * ((Δ.start : ℝ) + j)) =
      x ^ (Δ.exponent * (Δ.start : ℝ)) * (x ^ Δ.exponent) ^ j := by
    rw [mul_add, Real.rpow_add hx₀, ← Real.rpow_natCast (x ^ Δ.exponent) j,
      ← Real.rpow_mul hx₀.le]
  rw [hsplit, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end Langlands.KazhdanPatterson
