import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # Scalar eigenvalues of segment members and their ordered tensors -/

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

/-- In a segment of positive step, the lift of any scalar of absolute value below one, raised to
the coefficient exponent, acts by pairwise distinct scalars on the successive members. -/
theorem KPSegment.exists_injective_scalarPower_eigenvalues
    (Δ : KPSegment.{uF, uA, uV} G D ε) (e : ℕ) (he : e ≠ 0)
    (hexp : ∀ a : A, a ^ e = 1) (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (hstep : 0 < Δ.exponent)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) :
    ∃ z : ℕ → ℂ, Function.Injective z ∧
      letI := (D Δ.rank).topology
      ∀ j (v : (Δ.member j).obj),
        (Δ.member j).obj.representation (coverScalarPower (G Δ.rank) e a) v = z j • v := by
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
  let exp (j : ℕ) := Δ.exponent * ((Δ.start : ℝ) + j)
  let z (j : ℕ) : ℂ := (χ s : ℂ) * (x ^ exp j : ℝ)
  have hexpMono : StrictMono exp := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_left (add_lt_add_right hij' (Δ.start : ℝ)) hstep
  refine ⟨z, fun i j hij => ?_, ?_⟩
  · apply hexpMono.injective
    apply (Real.strictAnti_rpow_of_base_lt_one hx₀ hx₁).injective
    exact Complex.ofReal_injective (mul_left_cancel₀ (Units.ne_zero (χ s)) hij)
  · change ∀ j (v : Δ.base.obj),
      (kpRealPowerCharacter (projection (G Δ.rank)) (exp j) s : ℂ) •
        Δ.base.obj.representation s v = z j • v
    intro j v
    rw [hχ s v, smul_smul, coe_kpRealPowerCharacter, mul_comm]

section Tensor

variable {K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {H : Fˣ →* Fˣ →* A} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}

set_option maxHeartbeats 1500000 in
/-- The same sequence of distinct scalars reads the member in each block of any
metaplectic tensor product of an ordered family from the segment. -/
theorem KPSegment.exists_injective_blockScalarPower_eigenvalues
    (Δ : KPSegment.{uF, uA, uV} (fun r => (K r).pointwiseMul (determinantTwist H c)) D ε)
    (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1) (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (hstep : 0 < Δ.exponent)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id A)
      (Δ.shape.leviEmbedding F)) :
    let σ := (K Δ.degree).pointwiseMul (determinantTwist H c)
    letI := (D Δ.degree).topology
    ∃ z : ℕ → ℂ, Function.Injective z ∧
      ∀ (word : Fin Δ.shape.length → ℕ) (ω : Subgroup.center σ.Extension →* ℂˣ)
        (τ : GenuineSmoothRep.{uA, max uF uA, uV}
          (leviPreimageCoefficientInclusion Δ.shape σ) ε),
        IsGenuineMetaplecticTensorProduct Δ.shape e σ he (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hexp (fun i => D (Δ.shape.size i)) Δ.length_pos
          (fun i => Δ.member (word i)) ω τ →
        ∀ i (v : τ.obj), τ.obj.representation
          (coveredLeviBlockScalarPower Δ.shape σ (fun i => K (Δ.shape.size i)) H c m e i a) v =
            z (word i) • v := by
  obtain ⟨z, hz, hmember⟩ := Δ.exists_injective_scalarPower_eigenvalues
    e (by intro h; exact he (by simp [h])) hexp a ha hstep hbase
  refine ⟨z, hz, fun word ω τ hτ i => ?_⟩
  exact hτ.blockScalarPower_action Δ.shape e _ he (D Δ.degree) ε (fun i => K (Δ.shape.size i))
    H c m hexp (fun i => D (Δ.shape.size i)) Δ.length_pos i a (z (word i)) (hmember (word i))

end Tensor

end Langlands.KazhdanPatterson
