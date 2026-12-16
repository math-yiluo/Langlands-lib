import Langlands.Covering.KazhdanPatterson.KPSeparatedUnitComparison
import Langlands.Covering.KazhdanPatterson.KPComplementaryLeviRoots

/-! # Unit orbital factors on the parts of an intermediate Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape scalar)
open GeneralLinearGroup (integralSubgroup)
open CharZeroLocalField (residueChar)
open NormalizedTwoCocycle.Extension (projection)
open BaseChange MeasureTheory QuotientIntegration TraceFormula
open scoped Classical
open private integral_translate from Langlands.Covering.KazhdanPatterson.KPTameWeightedDescent
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace

variable {r n : ℕ} {c : ℤ} {F : Type} [Field F]

theorem reducedDiscriminant_scalar (a : Fˣ) (g : GeneralLinear r F) :
    kpReducedDiscriminant (scalar a * g) = kpReducedDiscriminant g := by
  have he : linearAdjoint (scalar a * g) = linearAdjoint g := by
    apply LinearMap.ext
    intro X
    let z : GeneralLinear r F := scalar a
    have hc : Commute z.val (g.val * X * g⁻¹.val) := by
      unfold z
      rw [Matrix.GeneralLinearGroup.coe_scalar]
      exact Matrix.scalar_commute _ (Commute.all _) _
    calc
      _ = z.val * (g.val * X * g⁻¹.val) * z⁻¹.val := by
        simp only [z, linearAdjoint_apply, Units.val_mul, mul_inv_rev, mul_assoc]
      _ = _ := by rw [hc.eq, mul_assoc, (show z.val * z⁻¹.val = 1 from z.val_inv), mul_one, linearAdjoint_apply]
  rw [kpReducedDiscriminant, kpAdjointPolynomial, he]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "G" => GeneralLinear r F
local notation "K" => integralSubgroup (Fin r) (FML.ringOfIntegers F)

/-- The Levi weight condition indexed by the rank of a part. -/
def PartWeight : {m : ℕ} → (B : BlockShape m) → (GeneralLinear m F → ℂ) → Prop
  | 0, _, _ => False
  | _+1, B, w => IsLeviWeight B w

/-- Local data for one factor on a fixed quotient by the centralizer of the power.
The same measure evaluates all the linear translates of the base point. -/
structure UnitOrbitData (n : ℕ) (c : ℤ) {r : ℕ} (B : BlockShape r) (x : B.Levi F) where
  hnF : (n : F) ≠ 0
  κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)
  H : Fˣ →* Fˣ →* rootsOfUnity n F
  D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r) H c)))
  base : D.base.toSubgroup = integralSubgroup (Fin r) (FML.ringOfIntegers F)
  ε : rootsOfUnity n F →* ℂˣ
  w : GeneralLinear r F → ℂ
  weight : PartWeight B w
  ν : Measure (LeftQuotient (glCentralizer (B.leviEmbedding F x ^ n)))

namespace UnitOrbitData
variable {B : BlockShape r} {x : B.Levi F} (T : UnitOrbitData n c B x)
local notation "ι" => B.leviEmbedding F
local notation "Q" => LeftQuotient (glCentralizer (ι x ^ n))

def linearIntegrand (z : B.Levi F) (q : Q) : ℂ :=
  (kpReducedWeylFactor (ι z) : ℂ) * (kpIntegralUnitFunction (q.out⁻¹ * ι z * q.out) * T.w q.out)

def coveredIntegrand (q : Q) : ℂ :=
  (kpReducedWeylFactor (ι x ^ n) : ℂ) *
    (kpCoveredIntegralUnitFunction _ T.D T.ε
      (kpTwistedStarMap T.hnF T.κ T.H c (q.out⁻¹ * ι x * q.out)) * T.w q.out)

def linear (z : B.Levi F) : ℂ := ∫ q, T.linearIntegrand z q ∂T.ν

def covered : ℂ := ∫ q, T.coveredIntegrand q ∂T.ν

variable [NeZero n]

theorem linear_diagonal (z : B.Levi F) (a : rootsOfUnity n F) :
    T.linear (translate B z (fun _ => a)) = T.linear z := by
  have he : ι (B.blockScalarLevi F fun _ => a.val) = scalar a.val := by
    apply Units.ext
    change (B.blockScalar F (fun _ => a.val)).val = _
    rw [B.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hm : (scalar a.val : G) ∈ K := by
    cases r with
    | zero => exact (False.elim T.weight)
    | succ r =>
      have h := integral_translate B (n := n) (x := (1 : B.Levi F))
        (by rw [map_one]; exact Subgroup.one_mem _) (fun _ => a)
      rw [translate, mul_one, he] at h
      exact h
  apply integral_congr_ae
  filter_upwards with q
  have hc := (Matrix.GeneralLinearGroup.scalar_commute a.val q.out⁻¹).symm
  have ht : q.out⁻¹ * (scalar a.val * ι z) * q.out = scalar a.val * (q.out⁻¹ * ι z * q.out) := by
    rw [← mul_assoc, show q.out⁻¹ * scalar a.val = scalar a.val * q.out⁻¹ from hc]
    simp only [mul_assoc]
  have hiff (g : G) : scalar a.val * g ∈ K ↔ g ∈ K :=
    ⟨fun h => by simpa using (K).mul_mem ((K).inv_mem hm) h, fun h => (K).mul_mem hm h⟩
  simp only [linearIntegrand, translate, map_mul, he, kpReducedWeylFactor,
    reducedDiscriminant_scalar, ht, kpIntegralUnitFunction, hiff]

variable [CharZero F]

theorem comparison (ho : Odd n) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    (hx : KPPrimaryLevi B x) (i : Fin B.length) :
    HasSum (fun a : relativeRoots B i n F => T.linear (translate B x a.val)) T.covered := by
  cases r with
  | zero => exact False.elim T.weight
  | succ r =>
    exact (tame_integral_transfer B T.hnF T.κ T.H T.D T.ε T.base ho hn hζ h1 hx i
      (isTameNormalization_reduced hn) (w := T.w) T.weight T.ν (fun q => q.out)).2

/-- Integrability of every factor for the same quotient measure. -/
theorem integrable (ho : Odd n) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    (hx : KPPrimaryLevi B x) (hs : Separated B (x ^ n)) (i : Fin B.length)
    (hi : Integrable (fun q => kpIntegralUnitFunction (q.out⁻¹ * ι x ^ n * q.out)) T.ν) :
    (∀ a : relativeRoots B i n F, Integrable (T.linearIntegrand (translate B x a.val)) T.ν) ∧
    Integrable T.coveredIntegrand T.ν := by
  cases r with
  | zero => exact False.elim T.weight
  | succ r =>
    obtain ⟨hl, hg, -⟩ := hs.unit_comparison B T.hnF T.κ T.H T.D T.ε T.base ho hn hζ h1 hx i
      (w := T.w) T.weight T.ν hi
    exact ⟨hl, hg⟩

end UnitOrbitData

variable {B : BlockShape r} {i : Fin B.length} {x : B.Levi F}

/-- Each component is evaluated on a fixed quotient even when the base element
is translated by independent block scalars. -/
theorem UnitOrbitData.comparison_translate [NeZero n] [CharZero F] (T : UnitOrbitData n c B x)
    (ho : Odd n) (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) (hx : KPPrimaryLevi B x) (i : Fin B.length)
    (b : Fin B.length → rootsOfUnity n F) :
    ∑' a : relativeRoots B i n F, T.linear (translate B (translate B x b) a.val) = T.covered := by
  let v := fun j => b j / b i
  have vi : v i = 1 := div_self' _
  let e : Equiv.Perm (relativeRoots B i n F) := {
    toFun a := ⟨fun j => a.val j * v j, by simp only [a.property, vi, mul_one]⟩
    invFun a := ⟨fun j => a.val j / v j, by simp only [a.property, vi, div_one]⟩
    left_inv a := Subtype.ext (funext fun j => mul_div_cancel_right _ _)
    right_inv a := Subtype.ext (funext fun j => div_mul_cancel _ _)
  }
  rw [← (T.comparison ho hn hζ h1 hx i).tsum_eq,
    ← e.tsum_eq (fun a => T.linear (translate B x a.val))]
  apply tsum_congr
  intro a
  rw [← T.linear_diagonal (translate B x (e a).val) (b i)]
  unfold translate
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
  congr 3
  funext j
  change (a.val j * b j).val = (b i * (a.val j * (b j / b i))).val
  apply congrArg (fun z : rootsOfUnity n F => z.val)
  rw [mul_left_comm, mul_div_cancel]

namespace Grouping
variable {D E : Grouping B i}

/-- Componentwise normalized matching implies the outer matching sum for any
complementary product, uniformly under an initial tuple of scalar translations. -/
theorem Complementary.unit_product [NeZero n] [CharZero F] (h : D.Complementary E)
    (ho : Odd n) (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) (hx : KPPrimaryLevi B x)
    (T : ∀ j, UnitOrbitData n c (E.P j) (E.component x j))
    (b : Fin B.length → rootsOfUnity n F) :
    ∑' a : D.Outer n F, ∏ j, (T j).linear (E.component (D.outerTranslate (translate B x b) a) j) =
      ∏ j, (T j).covered := by
  rw [h.outer_sum _ (fun j => (T j).linear) (fun j => (T j).linear_diagonal)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [component_translate]
  exact (T j).comparison_translate ho hn hζ (h1.block E.L j) (E.component_primary hx j) _ _

end Grouping
end Langlands.KazhdanPatterson.KPLeviClass
