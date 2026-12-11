import Langlands.Covering.KazhdanPatterson.KPSelectedEulerPartition
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedCutFormula

/-! # The simple intertwining integral over the selected product -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter KTheory _root_.MeasureTheory Set Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection)
open WeilHilbertSymbol (kpSimpleCorootWeight)
open scoped Classical NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable

universe u

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] {n r : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
  {i j : Fin r} (hne : i ≠ j) (S : Finset (FinitePlace K))

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "W" => kpSimpleCorootWeight (K := K) (n := n)
local notation "I" => KPSelectedProductIndex S
local notation "L" => KPSelectedProductCompletion S
set_option quotPrecheck false in
local notation "X" => (∀ k : I, L k)
local notation "P" => kpSelectedCoverPlaces S

/-- The selected-product integrand in the chart with no inverted coordinates. -/
def kpSimpleSelectedProductIntegrand (f : E → ℂ) (g : E) (x : X) : ℂ :=
  f (kpSimpleSelectedBruhatRemainder D hne P ∅ (kpSelectedProductToCover S x) * g)

variable [∀ v : KTheory.NumberFieldPlace K, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v : KTheory.NumberFieldPlace K, IsTopologicalGroup (D.localCocycle v).Extension]
  (ν : ∀ v : S, Measure (FiniteCompletion K v.1)) [∀ v, (ν v).IsAddHaarMeasure]

/-- On the right half-plane the integrand is integrable. The Euler-normalized
right limit is the sum of the rectangle boundary values weighted by their masses. -/
def KPSimpleSelectedEulerIntegralStatement {σ : RationalGL K r →* E} : Prop :=
  have := ‹∀ v, (ν v).IsAddHaarMeasure›;
  have := ‹∀ v : KTheory.NumberFieldPlace K, IsTopologicalGroup (D.localCocycle v).Extension›;
  letI := D.adelicTopology
  ∀ (U : UnipotentLiftFamily p σ), (∀ γ, p (σ γ) = AdelicGL.rational K r γ) →
    (∀ a : A, a ^ n = 1) → i.val + 1 = j.val →
    (∀ v ∉ P, v ∈ kpNumberFieldTamePlaces n) →
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    (primitiveRoots n K).Nonempty → (∀ v, ν v (v.1.adicCompletionIntegers K) = 1) →
    ∀ (G : ℂ → E → ℂ) (g : E),
    Continuous (Function.uncurry G) →
    (∀ (z : ℂ) (b : Fin r → Kˣ) (y : E), G z (σ (diagonalMatrixUnits K b) * y) = G z y) →
    (∀ (z : ℂ) (Y : Matrix (Fin r) (Fin r) (Adeles K)) (y : E),
      G z (borelUnipotentLift U Y * y) = G z y) →
    (∀ (z : ℂ) (y k : E), k ∈ D.liftedLevelAway (P : Set V) → G z (y * k * g) = G z (y * g)) →
    (∀ (z : ℂ) (a b : _root_.IdeleGroup K) (y : E),
      ((W z (e (b ^ n * a)))⁻¹ : ℂˣ) * G z (kpAdelicCorootLift D hne (e (b ^ n * a)) * y) =
        ((W z (e a))⁻¹ : ℂˣ) * G z (kpAdelicCorootLift D hne (e a) * y)) →
    let μ := Measure.pi (kpSelectedProductHaar S ν)
    let F z := kpSimpleSelectedProductIntegrand D hne S (G z) g
    (∀ z : ℂ, 0 < z.re → Integrable (F z) μ) ∧
    Tendsto (fun t : ℝ => kpSelectedEulerProductRatio S ((n : ℂ) * t) *
      ∫ x, F ((n : ℂ) * t) x ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' q : KPSelectedCutChoice S n,
        ((∏ k : I, (q k).elim 0 (fun _ => kpSelectedPowerClassMass S n k) : ℝ) : ℂ) *
          kpSimpleSelectedCutCoefficient D hne S (kpSelectedCutRepresentatives S q) 0 (G 0) g 0))

set_option maxHeartbeats 850000 in
theorem kpSimpleSelectedEulerIntegral {σ : RationalGL K r →* E} :
    KPSimpleSelectedEulerIntegralStatement D hne S ν (σ := σ) := by
  intro U hσ hA hij hS hOpen hπ hζ hν G g hG hdiag hupper hright hcov μ F
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let N : ℕ+ := ⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let C := KPSelectedCutChoice S n
  let a (q : C) := kpSelectedCutRepresentatives S q
  let R (q : C) := kpSelectedCutRectangle S n (a q)
  let H (q : C) (y : ℂ × X) := kpSimpleSelectedCutCoefficient D hne S (a q) y.1 (G y.1) g y.2
  let Fcut (q : C) (t : ℝ) (z : ℂ) (x : X) :=
    kpSelectedRectangleDensity S t (a q) x • H q (z, kpSelectedRectangleCoordinate S (a q) x)
  obtain ⟨hFin, hMeas, hDisj, hCover⟩ := kpSelectedEulerPartition S ν N hζ hν
  let : Finite C := hFin
  let : Fintype C := Fintype.ofFinite C
  change (∀ q : C, MeasurableSet (R q)) at hMeas
  change Pairwise (Function.onFun Disjoint R) at hDisj
  change (⋃ q : C, R q) = univ at hCover
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hF (z : ℂ) : Continuous (F z) := by
    change Continuous (fun x : X => G z (kpSimpleSelectedBruhatRemainder D hne P ∅
      (kpSelectedProductToCover S x) * g))
    exact hG.comp (continuous_const.prodMk
      (((continuous_kpSimpleSelectedBruhatRemainder D hA hOpen hπ hne P ∅).comp
        (continuous_kpSelectedProductToCover S)).mul continuous_const))
  have hRect (q : C) := kpSelectedEulerRectangle S ν n hζ hν (a q) (H q)
    (continuous_kpSimpleSelectedCutCoefficient D hne S hA hOpen hπ (a q) G g hG)
  have hFormula (z : ℂ) (q : C) {x : X} (hx : x ∈ R q) :=
    kpSimpleSelectedCutFormula D hne S U hσ hA hij hS z (G z) g (hdiag z) (hupper z)
      (hright z) (hcov z) (a q) x hx
  have hNorm (z : ℂ) (q : C) {x : X} (hx : x ∈ R q) :
      ‖Fcut q (z.re / (n : ℝ)) z x‖ = ‖F z x‖ := by
    change ‖Fcut q _ _ _‖ = ‖G z _‖
    rw [hFormula z q hx, norm_mul, (kpSelectedCutCoroot S n (a q) x hx).2 z]
    dsimp only [Fcut]
    rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  have hInt (z : ℂ) (hz : 0 < z.re) (q : C) : IntegrableOn (F z) (R q) μ := by
    have hcut : IntegrableOn (Fcut q (z.re / (n : ℝ)) z) (R q) μ :=
      (hRect q).1 _ (div_pos hz hn) z
    exact hcut.congr' (hF z).aestronglyMeasurable
      ((ae_restrict_iff' (hMeas q)).mpr (Eventually.of_forall fun x hx => hNorm z q hx))
  constructor
  · intro z hz
    simpa only [hCover, integrableOn_univ] using
      (integrableOn_finite_iUnion.mpr (hInt z hz) : IntegrableOn (F z) (⋃ q : C, R q) μ)
  · rw [tsum_fintype]
    have hMass (q : C) (k : I) :
        (a q k).elim 0 (fun _ => kpSelectedPowerClassMass S n k) =
          (q k).elim 0 (fun _ => kpSelectedPowerClassMass S n k) := by
      simp only [a, kpSelectedCutRepresentatives]
      cases q k <;> rfl
    have hLim (q : C) :
        Tendsto (fun t : ℝ => kpSelectedEulerProductRatio S ((n : ℂ) * t) *
          ∫ x in R q, Fcut q t ((n : ℂ) * t) x ∂μ) (𝓝[>] (0 : ℝ))
          (𝓝 (((∏ k : I, (q k).elim 0 (fun _ => kpSelectedPowerClassMass S n k) : ℝ) : ℂ) *
            H q (0, 0))) := by
      simpa only [hMass] using (hRect q).2
    refine (tendsto_finsetSum Finset.univ (fun q _ => hLim q)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    let z : ℂ := (n : ℂ) * (t : ℂ)
    have hz : 0 < z.re := by
      simpa only [z, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] using
        mul_pos hn (show 0 < t from ht)
    have hSplit : (∫ x, F z x ∂μ) = ∑ q : C, ∫ x in R q, F z x ∂μ := by
      rw [← integral_iUnion_fintype hMeas hDisj (hInt z hz), hCover, setIntegral_univ]
    have hEq (q : C) : EqOn (Fcut q t z) (F z) (R q) := by
      intro x hx
      change Fcut q t z x = G z _
      rw [hFormula z q hx, (kpSelectedCutCoroot S n (a q) x hx).1 t]
      dsimp only [Fcut]
      rw [NNReal.smul_def, Complex.real_smul]
    change (∑ q : C, kpSelectedEulerProductRatio S z * ∫ x in R q, Fcut q t z x ∂μ) =
      kpSelectedEulerProductRatio S z * ∫ x, F z x ∂μ
    rw [hSplit, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ =>
      congrArg (kpSelectedEulerProductRatio S z * ·) (setIntegral_congr_fun (hMeas q) (hEq q))

end Langlands.KazhdanPatterson
