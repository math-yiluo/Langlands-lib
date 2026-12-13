import Langlands.Representation.Shahidi.AdjacentExchangeUnfolding
import Langlands.Representation.Shahidi.OpenCellThreeBlockCoordinates
import Langlands.Representation.RankinSelberg.WhittakerRankCast
import Langlands.Representation.RankinSelberg.AdjacentRankModelStarOrbit
import Langlands.Representation.Conductor.ConductorMinimalityReduction

/-! # Reflection of the adjacent pivot to the corank-one integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.InducedTailIntermediate

universe uF

section Matrix

variable {K : Type uF} [Field K] (r : ℕ)

/-- The positive cyclic block permutation is the longest element followed
by reversal within the first block, with numerical rank transport. -/
theorem adjacentBlockWeyl_eq_long :
    blockWeyl 1 r K = swapRank 1 r K (weylLong (r + 1) K * rankInclusion 1 (weylLong r K)) := by
  apply Units.ext
  ext i j
  rw [OpenCell.blockWeyl_apply_val, OpenCell.swapRank_apply, weylLong_mul_entry]
  change _ = blockSum (weylLong r K, (1 : GeneralLinear 1 K)) _ _
  rw [OpenCell.blockSum_apply_val]
  simp only [Fin.val_rev, Fin.val_cast, weylLong_entry, OpenCell.one_apply_gl, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

end Matrix

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance glTopologicalGroup : IsTopologicalGroup (GeneralLinear (m + 1) F.Carrier) :=
  (T).generalLinearTopologicalGroup (m + 1)

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "N" => upperUnipotent (m + 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient m F.Carrier
local notation "abv" => normalizedAbsoluteValue T
local notation "w" => weylLong (m + 1) F.Carrier
local notation "w₂" => weylLong (m + 1 + 1) F.Carrier
local notation "ι" => inverseTranspose (m + 1) F.Carrier
local notation "ι₂" => inverseTranspose (m + 1 + 1) F.Carrier
local notation "σ" => swapRank 1 (m + 1) F.Carrier

/-- The column moves from the opposite radical to an upper translation. -/
theorem adjacentExchangeSecondArgument_reflected (g : G) (X : XMat) :
    rectangularExchangeSecondArgument F m 0 (w * ι g) X =
      σ (w₂ * ι₂ (rankInclusion 1 g) * upper r 1 F.Carrier X) := by
  let B := blockWeyl 1 r F.Carrier
  have hd : blockSum ((1 : GeneralLinear 1 F.Carrier), w * ι g) =
      B * σ (rankInclusion 1 (w * ι g)) * B⁻¹ :=
    (blockWeyl_conjugate_blockSum 1 r F.Carrier (w * ι g) 1).symm
  change blockSum ((1 : GeneralLinear 1 F.Carrier), w * ι g) *
    (B * σ (upper r 1 F.Carrier X) * B⁻¹) * B = _
  rw [hd, mul_assoc _ _ B, inv_mul_cancel_right, mul_assoc _ B⁻¹, inv_mul_cancel_left,
    show B = _ from adjacentBlockWeyl_eq_long (K := F.Carrier) r,
    ← map_mul, ← map_mul, Conductor.inverseTranspose_rankInclusion']
  rw [mul_assoc w₂, ← map_mul (rankInclusion 1), ← mul_assoc w, weylLong_mul_self, one_mul]

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- Rank transport and the upper-column translate of the larger Whittaker function. -/
def adjacentExchangeTranslate (W : WhittakerFunctions ψ (1 + m)) (X : XMat) :
    WhittakerFunctions ψ (m + 1) :=
  translateWhittaker ψ r (whittakerRankCast ψ (Nat.add_comm 1 m) W) (upper r 1 F.Carrier X)

theorem adjacentExchangeTranslate_apply (W : WhittakerFunctions ψ (1 + m)) (X : XMat)
    (g : GeneralLinear (r + 1) F.Carrier) :
    (adjacentExchangeTranslate F m ψ W X).val g = W.val (σ (g * upper r 1 F.Carrier X)) := by
  change (whittakerRankCast ψ (Nat.add_comm 1 m) W).val (g * upper r 1 F.Carrier X) = _
  rw [whittakerRankCast_apply]
  rfl

/-- Reflection exchanges the two complementary exponents. -/
theorem adjacentExchange_reflected_weight (g : G) (s : ℂ) :
    determinantWeight abv (w * ι g) (1 / 2 - s) = determinantWeight abv g (s - 1 / 2) := by
  have hd : (w * ι g).val.det = (ι g * w).val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm]
  conv_lhs => unfold determinantWeight; rw [hd]
  exact (adjacentRank_determinantWeight_reflected_base abv g (1 / 2 - s)).trans
    (by rw [neg_sub])

local notation "e" => quotientReflectionHomeomorph (m + 1) F.Carrier
local notation "R" => rightTranslate (upperUnipotent (m + 1) F.Carrier) (weylLong (m + 1) F.Carrier)

/-- The change of variable on the unipotent quotient is represented by
`g ↦ w · inverseTranspose g`. -/
theorem adjacentExchange_reflected_integrand (W : WhittakerFunctions ψ (1 + m))
    (W' : InverseWhittakerFunctions ψ m) (s : ℂ) (X : XMat) (q : Q) :
    rectangularExchangeQuotientIntegrand F m 0 ψ W W' s X (R (e q)) =
      corankOneIntegrand (ψ.scale (-1)) abv
        (firstDualFunction ψ r (adjacentExchangeTranslate F m ψ W X))
        (secondDualFunction ψ m W') s q := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [quotientReflectionHomeomorph_mk, rightTranslate_mk, quotientReflection_apply,
      mul_assoc, weylLong_mul_self, mul_one, corankOneIntegrand_mk,
      firstDualFunction_apply, secondDualFunction_apply, adjacentExchangeTranslate_apply]
    change rectangularExchangeQuotientFunction F m 0 ψ W W' s X (w * ι g) = _
    rw [rectangularExchangeQuotientFunction, adjacentExchangeSecondArgument_reflected]
    simp only [Nat.cast_zero, zero_add, adjacentExchange_reflected_weight]

variable [MeasurableSpace (LeftUnipotentQuotient m F.Carrier)]
  [BorelSpace (LeftUnipotentQuotient m F.Carrier)]

/-- The unfolded quotient integral equals the dual corank-one JPSS integral
with the reflected measure, with equivalent absolute convergence. -/
theorem adjacentExchange_eq_dual_corankOne (ν : Measure Q)
    (hν : ∀ g : G, MeasurePreserving (rightTranslate N g) ν ν)
    (W : WhittakerFunctions ψ (1 + m)) (W' : InverseWhittakerFunctions ψ m)
    (s : ℂ) (X : XMat) :
    let Z := rectangularExchangeQuotientIntegrand F m 0 ψ W W' s X
    let D := firstDualFunction ψ r (adjacentExchangeTranslate F m ψ W X)
    let D' := secondDualFunction ψ m W'
    let ν' := reflectedQuotientMeasure r F.Carrier ν
    (Integrable Z ν ↔ CorankOneConverges (ψ.scale (-1)) abv ν' D D' s) ∧
      (∫ q, Z q ∂ν) = corankOneIntegral (ψ.scale (-1)) abv ν' D D' s := by
  intro Z D D' ν'
  let a := (e).trans R
  have ha : MeasurePreserving a.toMeasurableEquiv ν' ν := by
    have he : MeasurePreserving e ν' ν :=
      ⟨(e).continuous.measurable, reflectedQuotientMeasure_involutive r F.Carrier ν⟩
    exact (hν w).comp he
  have hf : Z ∘ a.toMeasurableEquiv = corankOneIntegrand (ψ.scale (-1)) abv D D' s :=
    funext (adjacentExchange_reflected_integrand F m ψ W W' s X)
  unfold CorankOneConverges corankOneIntegral
  rw [← hf]
  exact ⟨(ha.integrable_comp_emb a.toMeasurableEquiv.measurableEmbedding).symm,
    (ha.integral_comp' Z).symm⟩

end Langlands.Shahidi
