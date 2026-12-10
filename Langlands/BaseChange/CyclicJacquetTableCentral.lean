import Langlands.BaseChange.CyclicJacquetSteinbergCellModel
import Langlands.Representation.Classification.ProductLeviCentralCharacter
import Langlands.Representation.Exponents.DescendingIntervalBlockScalarProof
import Langlands.Representation.RankinSelberg.WeightedWhittakerSquareReduction

/-!
# Central characters of cyclic Steinberg Jacquet tables

The norm of the scalar character in a target block is determined by the sizes
of its cells and the lengths of their preceding cuts.
-/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open Langlands.Parabolic Langlands.Classification Unramified

universe u v

variable {m r d : ℕ} (h : m + 1 = r * (d + 1)) {C : BlockShape (m + 1)}

/-- The real scalar exponent of a cell, including its rank as a factor. -/
def tableCellCentralExponent (a : Tables C (rowShape h)) (i : Fin C.length) (j : Fin r) : ℝ :=
  (a.1 i j : ℝ) * cyclicSteinbergCutExponent (d + 1) (∑ l with l < i, a.1 l j) (a.1 i j)

/-- The real scalar exponent in a target block of a cyclic Steinberg Jacquet table. -/
def tableBlockCentralExponent (a : Tables C (rowShape h)) (i : Fin C.length) : ℝ :=
  ∑ j : Fin r, tableCellCentralExponent h a i j

private theorem sum_positiveCells {t n : ℕ} (a : Fin t → ℕ) (ha : ∑ j, a j = n)
    (f : Fin t → ℝ) (hf : ∀ j, a j = 0 → f j = 0) :
    (∑ q : Fin (genShape a ha).length, f (genShapeIndex a ha q).val) = ∑ j, f j := by
  rw [← Equiv.sum_comp (genShapeIndex a ha).symm (fun j => f (genShapeIndex a ha j).val)]
  simp only [Equiv.apply_symm_apply]
  rw [show (Finset.univ : Finset {j : Fin t // 0 < a j}) =
    (Finset.univ : Finset (Fin t)).subtype (fun j => 0 < a j) by ext j; simp]
  rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · exact (hf j (Nat.eq_zero_of_not_pos hj)).symm

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "SmoothAt" k =>
  SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier)

private def HasScalarNorm {k : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear k F.Carrier) V) (s : ℝ) : Prop :=
  ∃ χ : F.Carrierˣ →* ℂˣ, HasScalarCharacter ρ GeneralLinear.scalar χ ∧
    ∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = (T).normalizedAbs (a : F.Carrier) ^ s

private theorem steinbergAtRank_squareIntegrable (k : ℕ) (hk : 0 < k) :
    (T).IsSquareIntegrable (cyclicSteinbergAtRank.{u, v} F k hk).representation := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact (CyclicCenteredSteinberg.steinberg_properties.{u, v} F l).2

set_option maxHeartbeats 1500000 in
private theorem phasedCut_hasScalarNorm (n b k : ℕ) (hk : 0 < k) (z : ℂˣ)
    (hz : ‖(z : ℂ)‖ = 1) :
    HasScalarNorm F (phasedSteinbergCut.{u, v} F n b k hk z).representation
      ((k : ℝ) * cyclicSteinbergCutExponent n b k) := by
  let A := cyclicSteinbergAtRank.{u, v} F k hk
  let s := cyclicSteinbergCutExponent n b k
  obtain ⟨c⟩ := RankinSelberg.nonempty_unitaryCentralCharacter_of_isSquareIntegrable T
    (steinbergAtRank_squareIntegrable.{u, v} F k hk)
  let ω := c.character.comp GeneralLinear.scalarToCenter
  let θ := (T).determinantPowerCharacter k s
  let ψ := (T).determinantUnramifiedCharacter k z
  have hω : HasScalarCharacter A.representation GeneralLinear.scalar ω :=
    fun a v => c.acts (GeneralLinear.scalarToCenter a) v
  refine ⟨(ω * θ.comp GeneralLinear.scalar) * ψ.comp GeneralLinear.scalar,
    hasScalarCharacter_twist ψ (hasScalarCharacter_twist θ hω), fun a => ?_⟩
  simp only [MonoidHom.mul_apply, Units.val_mul, norm_mul, MonoidHom.comp_apply]
  change (‖(c.character (GeneralLinear.scalarToCenter a) : ℂ)‖ *
      ‖(θ (GeneralLinear.scalar a) : ℂ)‖) * ‖(ψ (GeneralLinear.scalar a) : ℂ)‖ = _
  rw [c.norm_eq_one, (T).norm_determinantPowerCharacter_scalar, one_mul,
    (T).norm_determinantUnramifiedCharacter k z hz, mul_one]

private theorem hasScalarNorm_of_cast {k k' : ℕ} (e : k = k') (A : SmoothAt k) (s : ℝ)
    (hA : HasScalarNorm F (cast (congrArg (fun t => SmoothAt t) e) A).representation s) :
    HasScalarNorm F A.representation s := by
  subst k'
  exact hA

variable (ζ : ℂˣ) (w : MinimalRepresentatives (rowShape h) C)

/-- The positive entries of a target block, in their inducing order. -/
def targetCellIndex (i : Fin C.length) :
    Fin (target w i).length ≃ {j : Fin r // 0 < (tablesEquiv (rowShape h) C w).1 i j} :=
  genShapeIndex ((tablesEquiv (rowShape h) C w).1 i) ((tablesEquiv (rowShape h) C w).2.1 i)

attribute [local irreducible] source target

private abbrev cellFactors (i : Fin C.length) (q : Fin (target w i).length) :=
  targetCellFactor w F T (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w)) i q

set_option maxHeartbeats 2500000 in
private theorem targetFactor_hasScalarNorm (hζ : ‖(ζ : ℂ)‖ = 1)
    (i : Fin C.length) (q : Fin (target w i).length) :
    HasScalarNorm F (cellFactors.{u, v} h F ζ w i q).representation
      (tableCellCentralExponent h (tablesEquiv (rowShape h) C w) i (targetCellIndex h w i q).val) := by
  let e := targetCellIndex h w i
  obtain ⟨⟨j, hj⟩, rfl⟩ := e.symm.surjective q
  have hi : e (e.symm ⟨j, hj⟩) = ⟨j, hj⟩ := e.apply_symm_apply _
  change HasScalarNorm F (cellFactors.{u, v} h F ζ w i (tableTargetIndex w i j hj)).representation
    (tableCellCentralExponent h (tablesEquiv (rowShape h) C w) i (e (e.symm ⟨j, hj⟩)).val)
  rw [hi]
  apply hasScalarNorm_of_cast F (tableTargetIndex_size w i j hj)
  have hcell := cyclicJacquetSteinbergCellModel.{u, v} F h ζ w i j hj
  unfold CyclicJacquetSteinbergCellModelStatement at hcell
  dsimp only at hcell
  unfold cellFactors
  rw [hcell]
  exact phasedCut_hasScalarNorm F _ _ _ hj _ (by rw [Units.val_pow_eq_pow_val, norm_pow, hζ, one_pow])

set_option maxHeartbeats 2000000 in
private theorem targetBlock_hasScalarNorm (hζ : ‖(ζ : ℂ)‖ = 1) (i : Fin C.length) :
    HasScalarNorm F (RefinedInductionTensor.blockRepresentations F T C (target w)
      (targetTableFactors F T w (steinbergSourceCells.{u, v} F h ζ w)) i)
      (tableBlockCentralExponent h (tablesEquiv (rowShape h) C w) i) := by
  classical
  let D := target w i
  let σ (j : Fin D.length) := (cellFactors.{u, v} h F ζ w i j).representation
  let f := tableCellCentralExponent h (tablesEquiv (rowShape h) C w) i
  change HasScalarNorm F ((T).normalizedProductInduced D σ) _
  choose c hc hnorm using targetFactor_hasScalarNorm.{u, v} h F ζ w hζ i
  refine ⟨∏ j, c j, (T).hasScalarCharacter_normalizedProductInduced D hc, fun a => ?_⟩
  rw [MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod]
  simp_rw [hnorm]
  rw [← Real.rpow_sum_of_pos ((T).normalizedAbs_pos a.ne_zero)]
  congr 1
  with_unfolding_all
    exact sum_positiveCells ((tablesEquiv (rowShape h) C w).1 i)
      ((tablesEquiv (rowShape h) C w).2.1 i) f (fun j hj => by
        unfold f tableCellCentralExponent
        rw [hj, Nat.cast_zero, zero_mul])

/-- Each table summand has a scalar central character. On the block scalars
its norm is the product of the absolute values to the block exponents. -/
def CyclicJacquetTableCentralStatement : Prop :=
  ‖(ζ : ℂ)‖ = 1 →
  ∃ χ : Subgroup.center (C.Levi F.Carrier) →* ℂˣ,
    HasScalarCharacter (steinbergTableRepresentation.{u, v} F h ζ w)
      (Subgroup.center (C.Levi F.Carrier)).subtype χ ∧
    ∀ a : Fin C.length → F.Carrierˣ,
      ‖(χ (C.blockScalarToCenter F.Carrier a) : ℂ)‖ =
        ∏ i, (T).normalizedAbs (a i : F.Carrier) ^
          tableBlockCentralExponent h (tablesEquiv (rowShape h) C w) i

set_option maxHeartbeats 3000000 in
theorem cyclicJacquetTableCentral : CyclicJacquetTableCentralStatement.{u, v} h F ζ w := by
  intro hζ
  choose c hc hnorm using targetBlock_hasScalarNorm.{u, v} h F ζ w hζ
  let χ := ∏ i, (c i).comp (Pi.evalMonoidHom (fun _ : Fin C.length => F.Carrierˣ) i)
  let e := C.blockScalarCenterEquiv F.Carrier
  refine ⟨χ.comp e.symm.toMonoidHom, ?_, ?_⟩
  · intro z v
    obtain ⟨a, rfl⟩ := e.surjective z
    change (steinbergTableRepresentation.{u, v} F h ζ w) (C.blockScalarLevi F.Carrier a) v =
      (χ (e.symm (e a)) : ℂ) • v
    rw [MulEquiv.symm_apply_apply]
    exact C.hasScalarCharacter_blockTensor_splitCentre F.Carrier hc a v
  · intro a
    change ‖(χ (e.symm (e a)) : ℂ)‖ = _
    rw [MulEquiv.symm_apply_apply, MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod]
    exact Finset.prod_congr rfl fun i _ => hnorm i (a i)

end Langlands.BaseChange.CyclicJacquetTableRefinement
