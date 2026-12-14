import Langlands.Covering.KazhdanPatterson.KPSphericalParameter
import Langlands.Covering.KazhdanPatterson.KPSphericalModelRealization
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner

/-! # The half modulus of a power diagonal on the spherical lattice -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.CartanQuotient GeneralLinear.IwasawaCartan
open NormalizedTwoCocycle.Extension (projection sectionMap)
open Multiplicative Finset
open scoped NNReal

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} (hn : (n : F) ≠ 0)

local notation "L" => Multiplicative (Fin (r + 1) → ℤ)
local notation "q" => LocalField.residueCardinality F

/-- The character of the exponent lattice with prescribed coordinate values. -/
def kpLatticeCharacter (z : Fin (r+1) → ℂˣ) : L →* ℂˣ where
  toFun b := ∏ i, z i ^ toAdd b i
  map_one' := by simp
  map_mul' x y := by simp [zpow_add, prod_mul_distrib]

/-- The positive half modulus used by genuine induction agrees with the half
modulus normalizing the spherical double cosets. -/
theorem kpTorusHalfModulus_eq_diagonal (l : leviPreimage (BlockShape.singletons (r+1)) σ)
    (t : Fin (r+1) → Fˣ) (ht : projection σ l.val = diagonalUnits t) :
    ((kpTorusHalfModulus σ D hn l : ℝ≥0) : ℝ) = kpDiagonalHalfModulus F t := by
  have h : (projection σ l.val).val = Matrix.diagonal fun i => (t i : F) := by
    rw [ht, diagonalUnits_val]
  rw [kpTorusHalfModulus_val, kpTorusModulus_eq hn l t h, Real.coe_sqrt,
    coe_upperRootProduct_one, kpDiagonalHalfModulus]
  simp only [LocalFieldData.normalizedAbsUnits_coe, BaseChange.GeneralLinearActual.normalizedAbs_ofInstances]
  rw [Real.sqrt_prod _ (fun i _ => prod_nonneg fun j _ => div_nonneg
    (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _))]
  refine prod_congr rfl fun i _ => ?_
  rw [Real.sqrt_prod _ (fun j _ => div_nonneg (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)),
    ← prod_filter, show univ.filter (fun j => i < j) = Ioi i by ext; simp]
  simp only [map_div₀]

variable {G C : Type} [Group G] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) r G C)

/-- The lattice normalization holds for arbitrary exponent tuples, including
those outside the dominant chamber. -/
theorem CoverSphericalModel.latticeModulus_eq_diagonal (ho : FML.ord F (M.ϖ : F) = 1)
    (b : L) : (M.latticeModulus b : ℂ) =
      (kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ (toAdd b)) ^ M.n) : ℂ) := by
  have hq : (0 : ℝ) < q := residueCardinality_pos
  have hm : 0 ≤ kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ (toAdd b)) ^ M.n) := by
    unfold kpDiagonalHalfModulus
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> positivity
  rw [M.latticeModulus_apply, ← Complex.ofReal_zpow]
  apply congrArg Complex.ofReal
  apply (sq_eq_sq₀ (by positivity) hm).mp
  rw [← zpow_ofNat, ← zpow_mul, mul_comm _ (2 : ℤ), zpow_mul, zpow_ofNat, Real.sq_sqrt hq.le]
  have he (i j : Fin (r+1)) :
      LocalField.residueNormalizedAbsoluteValue F
        ((((uniformizerDiagonal M.ϖ (toAdd b) ^ M.n) i : Fˣ) : F) /
          (uniformizerDiagonal M.ϖ (toAdd b) ^ M.n) j) =
        ((q : ℝ) ^ (-(toAdd b i - toAdd b j))) ^ M.n := by
    simp only [Pi.pow_apply, uniformizerDiagonal, Units.val_pow_eq_pow_val, ← div_pow,
      map_pow, map_div₀, abv_uniformizer_zpow ho, ← zpow_sub₀ hq.ne', neg_sub_neg]
    rw [neg_sub]
  unfold kpDiagonalHalfModulus
  simp only [← prod_filter, ← prod_pow, Real.sq_sqrt (AbsoluteValue.nonneg _ _)]
  simp only [he, prod_pow, prod_zpow_eq_zpow_sum hq.ne', sum_neg_distrib]
  rw [neg_mul, mul_comm (M.n : ℤ), ← neg_mul, zpow_mul, zpow_natCast]
  rfl

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (P : KPPrincipalSeriesCharacter σ D ε)

/-- The transformation law for scalar values on the entire power lattice,
expressed in the normalized parameters of the spherical model. -/
theorem KPPrincipalSeriesCharacter.scalarValue_lattice_mul
    (N : CoverSphericalModel (ValuativeRel.valuation F) r σ.Extension C)
    (hnN : N.n = n) (ht : N.t = kpSphericalTorus H c hA hσ N.ϖ)
    (ho : FML.ord F (N.ϖ : F) = 1) (z : Fin (r+1) → ℂˣ)
    (hz : ∀ b : L, P.centralCharacter (kpTorusPowerSection σ H c n hA hσ
      (uniformizerDiagonal N.ϖ (toAdd b))) = kpLatticeCharacter z b)
    (f : letI := D.topology; (P.principalSeries hn).obj) (b : L) (y : σ.Extension) :
    P.scalarValue hn f (N.t b * y) =
      ((kpLatticeCharacter z * N.latticeModulus) b : ℂ) * P.scalarValue hn f y := by
  let t := uniformizerDiagonal N.ϖ (toAdd b)
  let a := kpTorusPowerSection σ H c n hA hσ t
  let x : P.subgroup := ⟨a.val, P.maximal.center_le a.property⟩
  have he : N.t b = x.val.val := by rw [ht]; rfl
  have hw : P.character x = kpLatticeCharacter z b := hz b
  have hp : projection σ x.val.val = diagonalUnits (t ^ n) := rfl
  rw [he, P.scalarValue_mul hn f x, kpTorusHalfModulus_eq_diagonal hn x.val _ hp,
    hw, MonoidHom.mul_apply, Units.val_mul, N.latticeModulus_eq_diagonal ho, hnN, mul_comm
      (kpDiagonalHalfModulus F (t ^ n) : ℂ)]

end Langlands.KazhdanPatterson
