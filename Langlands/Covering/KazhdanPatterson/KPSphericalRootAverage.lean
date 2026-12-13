import Langlands.Covering.KazhdanPatterson.KPSphericalTruncatedRoot
import Langlands.Covering.KazhdanPatterson.KPSphericalRootShell
import Langlands.Group.GL.MirabolicTailConullProof

/-! # The truncated integral of a congruence average -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  GeneralLinear.Iwasawa GeneralLinear.TorusConjugateIntegral Conductor Multiplicative
  Filter MeasureTheory _root_.Topology

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (b : SphericalDominantExponents m)
  (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m)) [U.FiniteIndex]
  {i j : Fin (m+1)} (h : i.val + 1 = j.val)
  (z : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)

local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "P" => MonoidHom.ker (reduction (Valuation.integer (ValuativeRel.valuation F)) m)
local notation "Q" => P ⧸ Subgroup.subgroupOf U P
local notation "ω" => z * latticeModulus M
local notation "S" => integralPerm v (simpleReflection i j)
local notation "t" => M.t (ofAdd b.val)

include hz in
lemma continuous_rootValueAt_cartan (k : K) :
    Continuous (M.rootValueAt h ω (M.κ k * t)) := by
  have hu : Continuous (fun x : F => (simpleUpper h x).val) :=
    GeneralLinear.continuous_transvectionUnit i j (ne_of_succ h)
  have hop : IsOpen (K : Set (GeneralLinear (m+1) F)) :=
    isOpen_integralSubgroup _ m Valuation.isOpen_integer
  apply continuous_iff_continuousAt.mpr
  intro x
  let u := fun y : F => (simpleUpper h x)⁻¹ * simpleUpper h y
  have hc : Continuous (fun y => (u y).val) := continuous_const.mul hu
  let a := fun y => k.val⁻¹ * (u y).val * k.val
  have ha : Continuous a := (continuous_const.mul hc).mul continuous_const
  let r := torus M.ϖ (M.n • b.val)
  have hr : Continuous (fun y => r⁻¹ * a y * r) := (continuous_const.mul ha).mul continuous_const
  have hm : ∀ᶠ y in 𝓝 x, (u y).val ∈ K := hc.continuousAt.eventually
    (hop.eventually_mem (by simp [u]))
  have he : ∀ᶠ y in 𝓝 x, r⁻¹ * a y * r ∈ K := hr.continuousAt.eventually
    (hop.eventually_mem (by simp [a, u]))
  apply ContinuousAt.congr (continuousAt_const (y := M.rootValueAt h ω (M.κ k * t) x))
  filter_upwards [hm, he] with y hy hey
  let ky : K := ⟨_, hy⟩
  have hky : (k⁻¹ * ky * k).val ∈ conjIntegral v M.ϖ (M.n • b.val) :=
    (mem_conjIntegral v _).mpr ⟨(k⁻¹ * ky * k).property, hey⟩
  have hanti : Antitone (M.n • toAdd (ofAdd b.val)) := fun i j hij =>
    nsmul_le_nsmul_right (b.property.1 hij) _
  have hcj := M.t_inv_mul_κ_mul_t_of_antitone (ofAdd b.val) hanti ⟨_, hky⟩
  change (t)⁻¹ * M.κ (k⁻¹ * ky * k) * t = M.κ (conjIntegralConj M.ϖ _ ⟨_, hky⟩) at hcj
  have heq : M.nU (simpleUpper h y) = M.nU (simpleUpper h x) * M.κ ky := by
    rw [← M.nU_eq_κ (u y) ky rfl, ← map_mul, show simpleUpper h x * u y = _ from mul_inv_cancel_left _ _]
  unfold rootValueAt
  rw [heq, ← (M.isSemiSpherical_sphericalVector ω (M.mul_modulus_scalar z hz)).mul_κ
    ((M.κ S)⁻¹ * M.nU (simpleUpper h x) * (M.κ k * t)) (conjIntegralConj M.ϖ _ ⟨_, hky⟩),
    ← hcj, map_mul, map_mul, map_inv]
  congr 1
  group

/-- The normalized average after inserting an arbitrary group element on the left. -/
def translatedAverage (k : K) (g : E) : ℂ :=
  sphericalFiniteAverage P U (fun p => M.sphericalVector ω (g * (M.κ (p * k) * t)) / M.cartanFactor b)

lemma translatedAverage_one (k : K) :
    M.translatedAverage b U z k 1 = M.congruenceAverage b ω U k := by
  simp only [translatedAverage, one_mul, congruenceAverage]
  rfl

/-- Insert the simple-root integrand into the normalized average. -/
def rootAverage (k : K) (x : F) : ℂ :=
  M.translatedAverage b U z k ((M.κ S)⁻¹ * M.nU (simpleUpper h x))

lemma rootAverage_eq (k : K) (x : F) :
    M.rootAverage b U h z k x = sphericalFiniteAverage P U
      (fun p => M.rootValueAt h ω (M.κ (p * k) * t) x / M.cartanFactor b) := rfl

include hz in
lemma continuous_rootAverage (k : K) : Continuous (M.rootAverage b U h z k) := by
  let : Fintype (Q) := Fintype.ofFinite _
  rw [funext (M.rootAverage_eq b U h z k)]
  simp only [sphericalFiniteAverage, LinearMap.coe_mk, AddHom.coe_mk, finsum_eq_sum_of_fintype]
  exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (M.continuous_rootValueAt_cartan b h z hz _).div_const _)

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

include hz

lemma ballIntegral_rootAverage (k : K) (l : ℤ) :
    ballIntegral μ (M.rootAverage b U h z k) l = sphericalFiniteAverage P U
      (fun p => ballIntegral μ (M.rootValueAt h ω (M.κ (p * k) * t)) l / M.cartanFactor b) := by
  let : Fintype (Q) := Fintype.ofFinite _
  rw [funext (M.rootAverage_eq b U h z k)]
  simp only [sphericalFiniteAverage, LinearMap.coe_mk, AddHom.coe_mk, finsum_eq_sum_of_fintype,
    ballIntegral, integral_const_mul]
  rw [integral_finsetSum]
  · simp only [integral_div]
  · exact fun x _ => ((M.continuous_rootValueAt_cartan b h z hz _).div_const _).continuousOn.integrableOn_compact
      (isCompact_orderBall _)

lemma eventually_ballDifference_rootAverage (ho : FML.ord F (M.ϖ : F) = 1) (A : ℂ)
    (hA : ∀ᶠ l in atTop, M.truncatedRoot h μ z 1 l = A) (k : K) :
    ∀ᶠ l in atTop, ballDifference μ M.n (z (latticeRoot i j) : ℂ) (M.rootAverage b U h z k) l =
      A * M.congruenceAverage b (z.comp (latticeSwap i j) * M.latticeModulus) U k := by
  let : Fintype (Q) := Fintype.ofFinite _
  have he := eventually_all.mpr (fun x : Q =>
    M.eventually_truncatedRoot h μ z hz ho A hA (M.κ (x.out.val * k) * t))
  filter_upwards [he] with l hl
  rw [ballDifference, M.ballIntegral_rootAverage b U h z hz, M.ballIntegral_rootAverage b U h z hz]
  simp only [congruenceAverage, cartanIntegrand, sphericalFiniteAverage, LinearMap.coe_mk,
    AddHom.coe_mk, finsum_eq_sum_of_fintype]
  rw [mul_left_comm _ ((Nat.card (Q) : ℂ)⁻¹), mul_left_comm A ((Nat.card (Q) : ℂ)⁻¹),
    ← mul_sub, Finset.mul_sum, Finset.mul_sum _ _ A, ← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc]
  exact congrArg (· / M.cartanFactor b) (hl x)

end Langlands.KazhdanPatterson.CoverSphericalModel
