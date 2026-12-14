import Langlands.Covering.KazhdanPatterson.KPTraceIntegralPower
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap

/-! # The common integral unit factor on conjugates outside finitely many places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Global KTheory BaseChange JacquetLanglands
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "X" => RationalGL K r
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (O w)
local notation "L" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r
local notation "B" => fun w => baseChange K (F w) r
local notation "p" => kpNumberFieldAdelicProjection D

/-- The inverse coefficient character on the preimage of the integral level,
extended by zero. The normalization uses the cocycle coordinates. -/
def kpTraceTailUnit (ε : A →* ℂˣ) (w : V) (z : (D.localCocycle w).Extension) : ℂ :=
  if z.right ∈ (I) w then ((ε z.left)⁻¹ : ℂˣ) else 0

omit [NeZero n] in
private theorem conjugate_power_mem (hA : ∀ a : A, a ^ n = 1) (w : V)
    (b : GeneralLinear r (F w)) (hb : b ∈ L w)
    (z : (D.localCocycle w).Extension) (hz : z ∈ D.liftedLevel w) (he : z.right = b ^ n)
    (g : (D.localCocycle w).Extension) (hg : g.right⁻¹ * b * g.right ∈ L w) :
    g⁻¹ * z * g ∈ D.liftedLevel w := by
  let s := sectionMap (D.localCocycle w) b
  have hs : s ∈ D.liftedLevel w := (D.mem_liftedLevel_iff _ _).mpr ⟨rfl,hb⟩
  have heq : z = s ^ n := by
    apply NormalizedTwoCocycle.Extension.ext
    · exact ((D.mem_liftedLevel_iff _ _).mp hz).1.trans
        ((D.mem_liftedLevel_iff _ _).mp ((D.liftedLevel w).pow_mem hs n)).1.symm
    · change z.right = projection (D.localCocycle w) (s ^ n)
      rw [map_pow]; exact he
  have hc := conj_pow (a := g⁻¹) (b := s) (i := n)
  rw [inv_inv] at hc
  rw [heq, ← hc, pow_eq_kpNthPowerLift _ hA]
  apply Subgroup.pow_mem
  rw [map_mul, map_mul, map_inv]
  exact (D.mem_liftedLevel_iff _ _).mpr ⟨rfl,hg⟩

/-- Uniform pointwise equality of the unit factors along the two orbits.
The exceptional set may depend on the representative of the power. -/
theorem kpTraceTailUnit_eventually (hA : ∀ a : A, a ^ n = 1) (ε : A →* ℂˣ)
    {x : X} (hx : IsRegularSemisimple (x ^ n)) (z : D.RestrictedLocalCovers)
    (hz : p (D.coverMap z) = AdelicGL.rational K r (x ^ n)) :
    ∀ᶠ w : V in cofinite, ∀ g : (D.localCocycle w).Extension,
      kpTraceTailUnit D ε w (g⁻¹ * z w * g) =
        if g.right⁻¹ * (B) w x * g.right ∈ (I) w then 1 else 0 := by
  filter_upwards [kpTrace_integral_pow_iff hx, z.eventually, eventually_adelicTameLinearLevel_eq n r]
    with w hw hlevel hl g
  have he : (z w).right = ((B) w x) ^ n := by
    rw [← kpAdelicGLEval_projection_coverMap D, hz, kpAdelicGLEval_rational, ← map_pow]
    rfl
  have hb : (B) w x ∈ L w := by
    have hb' := ((D.mem_liftedLevel_iff _ _).mp hlevel).2
    rw [he, hl] at hb'
    rw [hl]
    simpa using (hw 1).mp (by simpa using hb')
  have hp : (g⁻¹ * z w * g).right = (g.right⁻¹ * (B) w x * g.right) ^ n := by
    change projection (D.localCocycle w) (g⁻¹ * z w * g) = _
    have hc := conj_pow (a := g.right⁻¹) (b := (B) w x) (i := n)
    rw [inv_inv] at hc
    rw [map_mul, map_mul, map_inv, hc]
    exact congrArg (fun t => g.right⁻¹ * t * g.right) he
  unfold kpTraceTailUnit
  rw [hp, hw]
  split
  · rename_i hg
    have hm := conjugate_power_mem D hA w _ hb _ hlevel he g (by rw [hl]; exact hg)
    rw [((D.mem_liftedLevel_iff _ _).mp hm).1, map_one, inv_one]
    rfl
  · rfl

end Langlands.KazhdanPatterson
