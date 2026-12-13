import Langlands.Representation.Shahidi.AdjacentColumnStability
import Langlands.Representation.Shahidi.EqualRankPrincipalFourier

/-! # The adjacent quotient as a smooth function of the column -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixBorel : BorelSpace (Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (m + 1) → Fin 1 → F.Carrier))

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier m
local notation "σ" => swapRank 1 (m + 1) F.Carrier
local notation "B" => blockWeyl 1 (m + 1) F.Carrier
local notation "A" => rectangularExchangeSecondArgument F m 0
local notation "G₂" => GeneralLinear (1 + m + 1) F.Carrier
local notation "N" => upperUnipotent (m + 1) F.Carrier
local notation "abv" => normalizedAbsoluteValue T
private local instance glTopologicalGroup : IsTopologicalGroup G :=
  (T).generalLinearTopologicalGroup (m + 1)

/-- The diagonal pivot and upper column follow the block permutation. -/
theorem adjacentExchangeSecondArgument_eq (g : G) (X : XMat) :
    A g X = B * σ (rankInclusion 1 g * upper r 1 F.Carrier X) := by
  have hd : blockSum ((1 : GeneralLinear 1 F.Carrier), g) =
      B * σ (rankInclusion 1 g) * B⁻¹ :=
    (blockWeyl_conjugate_blockSum 1 r F.Carrier g 1).symm
  change blockSum ((1 : GeneralLinear 1 F.Carrier), g) *
    (B * σ (upper r 1 F.Carrier X) * B⁻¹) * B = _
  rw [hd, mul_assoc _ _ B, inv_mul_cancel_right, mul_assoc _ B⁻¹, inv_mul_cancel_left,
    map_mul, mul_assoc]

theorem adjacentExchangeSecondArgument_mul (g k : G) (X : XMat) :
    A g (k.val * X) * σ (rankInclusion 1 k) = A (g * k) X := by
  have he : upper r 1 F.Carrier (k.val * X) * rankInclusion 1 k =
      rankInclusion 1 k * upper r 1 F.Carrier X := by
    change upper r 1 F.Carrier (k.val * X) * blockSum (k, (1 : GeneralLinear 1 F.Carrier)) =
      blockSum (k, (1 : GeneralLinear 1 F.Carrier)) * upper r 1 F.Carrier X
    simpa only [Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      using upper_mul_blockSum 1 r (k.val * X) k (1 : GeneralLinear 1 F.Carrier)
  rw [adjacentExchangeSecondArgument_eq, adjacentExchangeSecondArgument_eq, mul_assoc,
    ← map_mul, mul_assoc, he, map_mul (rankInclusion 1), mul_assoc]

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  [MeasurableSpace (LeftUnipotentQuotient m F.Carrier)]
  (ν : Measure (LeftUnipotentQuotient m F.Carrier)) (W : WhittakerFunctions ψ (1 + m)) (W' : InverseWhittakerFunctions ψ m)
  (s : ℂ)

/-- Integral of the unfolded adjacent kernel at one column. -/
def adjacentQuotientColumn (X : XMat) : ℂ :=
  ∫ q, rectangularExchangeQuotientIntegrand F m 0 ψ W W' s X q ∂ν

local notation "H" => adjacentQuotientColumn F m ψ ν W W' s

set_option maxHeartbeats 1000000 in
theorem isLocallyConstant_adjacentQuotientColumn (J : OpenSubgroup G₂)
    (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g) : IsLocallyConstant H := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro X
  have hc : Continuous (fun Y : XMat => intertwiningUnipotent 1 r F.Carrier (Y - X)) :=
    (continuous_intertwiningUnipotent 1 r F.Carrier).comp (continuous_id.sub continuous_const)
  have hx : intertwiningUnipotent 1 r F.Carrier (X - X) ∈ J := by simp
  filter_upwards [(J.isOpen.preimage hc).mem_nhds hx] with Y hY
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    have he : A g X * intertwiningUnipotent 1 r F.Carrier (Y - X) = A g Y := by
      rw [adjacentExchangeSecondArgument_eq, adjacentExchangeSecondArgument_eq,
        intertwiningUnipotent, mul_assoc, ← map_mul, mul_assoc, ← upper_add, add_sub_cancel]
    have hw := hJ (A g X) ⟨_, hY⟩
    change W.val (A g X * intertwiningUnipotent 1 r F.Carrier (Y - X)) = _ at hw
    rw [he] at hw
    change rectangularExchangeQuotientFunction F m 0 ψ W W' s Y g =
      rectangularExchangeQuotientFunction F m 0 ψ W W' s X g
    rw [rectangularExchangeQuotientFunction, rectangularExchangeQuotientFunction, hw]

variable [BorelSpace (LeftUnipotentQuotient m F.Carrier)]

set_option maxHeartbeats 1000000 in
theorem adjacentQuotientColumn_mul (hν : ∀ g : G, MeasurePreserving (rightTranslate N g) ν ν)
    {j : ℕ} (hW : ∀ (g : G₂) (k : K j), W.val (g * σ (rankInclusion 1 k.val)) = W.val g)
    (hW' : ∀ (g : G) (k : K j), W'.val (g * k.val) = W'.val g)
    (k : K j) (X : XMat) : H (k.val.val * X) = H X := by
  have hd : abv k.val.val.det = 1 := by
    have he : (T).normalizedAbsHom k.val.val.det = 1 :=
      congrArg Units.val (NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup
        k.val (equalRankPrincipalLevel_le_integral F m j k.property))
    change ((T).normalizedAbsHom k.val.val.det : ℝ) = 1
    rw [he]
    rfl
  have hm : MeasurePreserving (rightTranslate N k.val).toMeasurableEquiv ν ν := hν k.val
  unfold adjacentQuotientColumn
  rw [← hm.integral_comp' (rectangularExchangeQuotientIntegrand F m 0 ψ W W' s X)]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    change _ = rectangularExchangeQuotientIntegrand F m 0 ψ W W' s X (rightTranslate N k.val _)
    rw [rightTranslate_mk]
    change rectangularExchangeQuotientFunction F m 0 ψ W W' s (k.val.val * X) g =
      rectangularExchangeQuotientFunction F m 0 ψ W W' s X (g * k.val)
    rw [rectangularExchangeQuotientFunction, rectangularExchangeQuotientFunction,
      ← adjacentExchangeSecondArgument_mul, hW, hW']
    simp only [determinantWeight, Units.val_mul, Matrix.det_mul, map_mul, hd, mul_one]

/-- The phased quotient integral on any sufficiently large compact open
column subgroup is its integral on the box dual to the principal row level. -/
theorem adjacentQuotientColumn_stable
    (hν : ∀ g : G, MeasurePreserving (rightTranslate N g) ν ν)
    (J : OpenSubgroup G₂) (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g)
    {j : ℕ} (hj : 0 < j)
    (hW : ∀ (g : G₂) (k : K j), W.val (g * σ (rankInclusion 1 k.val)) = W.val g)
    (hW' : ∀ (g : G) (k : K j), W'.val (g * k.val) = W'.val g)
    (μ : Measure XMat) [μ.IsAddHaarMeasure] (P : OpenAddSubgroup XMat)
    (hc : IsCompact (P : Set XMat)) (hP : adjacentColumnBox F m ψ j ≤ P) :
    (∫ X in (P : Set XMat), ψ.complex (-(X (Fin.last m) 0)) * H X ∂μ) =
      ∫ X in (adjacentColumnBox F m ψ j : Set XMat), ψ.complex (-(X (Fin.last m) 0)) * H X ∂μ := by
  apply adjacentColumnIntegral_stable F m ψ hj μ P hP H
    (adjacentQuotientColumn_mul F m ψ ν W W' s hν hW hW')
  have he : Continuous (fun X : XMat => X (Fin.last m) (0 : Fin 1)) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (Fin.last m))
  exact ((ψ.continuous_complex.comp he.neg).mul
    (isLocallyConstant_adjacentQuotientColumn F m ψ ν W W' s J hJ).continuous).continuousOn.integrableOn_compact hc

end Langlands.Shahidi
