import Langlands.Representation.RealReductive.IwasawaNilpotentRemainder
import Langlands.Representation.RealReductive.SphericalXiIncrementLaw
import Langlands.Representation.RealReductive.SphericalXiLogComparison

/-! # Normalized logarithmic translates of the spherical function -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.Analysis Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K
local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

private def expNeg (X : d.split) : G := R.exp (-(X : R.lieAlgebra))

private theorem continuous_expNeg : Continuous d.expNeg :=
  R.continuous_exp.comp continuous_subtype_val.neg

private theorem expNeg_add (X Y : d.split) : d.expNeg (X + Y) = d.expNeg X * d.expNeg Y := by
  have hcomm : Commute (((-X : d.split) : R.lieAlgebra) : 𝔸)
      (((-Y : d.split) : R.lieAlgebra) : 𝔸) :=
    sub_eq_zero.mp (congrArg (fun Z : d.split => ((Z : R.lieAlgebra) : 𝔸))
      (d.isMaximalAbelian.prop.2.trivial (-X) (-Y)))
  simpa only [expNeg, AddMemClass.coe_add, NegMemClass.coe_neg, neg_add] using
    R.exp_add_of_commute hcomm

/-- The logarithm of `exp (rho X) * Xi (exp (-X))`. -/
def normalizedSphericalLog (X : d.split) : ℝ :=
  d.rho X + Real.log (sphericalXi d (d.expNeg X))

theorem continuous_normalizedSphericalLog : Continuous d.normalizedSphericalLog :=
  d.rho.continuous_of_finiteDimensional.add
    (((continuous_sphericalXi d).comp d.continuous_expNeg).log (fun _ => (sphericalXi_pos d _).ne'))

theorem abs_normalizedSphericalLog_add_sub_le (X Y : d.split) :
    |d.normalizedSphericalLog (X + Y) - d.normalizedSphericalLog X| ≤
      |d.rho Y| + d.iwasawaLogModulus (R.exp (-(Y : R.lieAlgebra))) := by
  rw [normalizedSphericalLog, normalizedSphericalLog, map_add, d.expNeg_add,
    add_sub_add_comm, add_sub_cancel_left]
  exact (abs_add_le _ _).trans (add_le_add_right (d.abs_log_sphericalXi_mul_sub_le
    (d.expNeg X) (d.expNeg Y)) _)

private def exactIncrementExponent (X z : d.split) (k : K) : ℝ :=
  d.rho (d.sphericalIncrement z k) +
    Real.log (sphericalXi d (d.expNeg X * ((k : G) * d.expNeg z))) -
    Real.log (sphericalXi d (d.expNeg X))

private theorem logIntegral_exactIncrementExponent (X z : d.split) :
    logIntegralExp dk (d.sphericalIncrementWeight z) (d.exactIncrementExponent X z) = 0 := by
  have hvalue (k : K) :
      d.sphericalIncrementWeight z k * Real.exp (d.exactIncrementExponent X z k) =
        sphericalXi d (d.expNeg X * (k : G) * d.expNeg z) /
          (sphericalXi d (d.expNeg X) * sphericalXi d (d.expNeg z)) := by
    dsimp only [sphericalIncrementWeight, exactIncrementExponent, sphericalIncrement, iwasawaWeight]
    rw [map_neg, Real.exp_sub, Real.exp_add, Real.exp_neg,
      Real.exp_log (sphericalXi_pos d _), Real.exp_log (sphericalXi_pos d _),
      mul_assoc (d.expNeg X)]
    field_simp [Real.exp_ne_zero, (sphericalXi_pos d _).ne']
    rfl
  unfold logIntegralExp
  simp_rw [hvalue]
  rw [integral_div, integral_sphericalXi_mul_compact_mul,
    div_self (mul_ne_zero (sphericalXi_pos d _).ne' (sphericalXi_pos d _).ne'), Real.log_one]

private theorem tendsto_sphericalLogMean (hR : R.IsInnerType) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ 𝔫) (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    {l : Filter d.split} (hα : ∀ i, Tendsto (α i) l atTop) (z : d.split) :
    Tendsto (fun X => logIntegralExp dk (d.sphericalIncrementWeight z)
      (fun k => d.normalizedSphericalLog (X + d.sphericalIncrement z k) -
        d.normalizedSphericalLog X)) l (𝓝 0) := by
  let s (k : K) : G := (k : G) * d.expNeg z
  have hs : Continuous s := continuous_subtype_val.mul_const _
  have hmod : Tendsto (fun g : G => d.iwasawaLogModulus g⁻¹) (𝓝 1) (𝓝 0) :=
    d.tendsto_iwasawaLogModulus.comp (by simpa only [inv_one] using
      (continuous_inv.continuousAt (x := (1 : G))).tendsto)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear := d.eventually_iwasawaNilpotentRemainder_mem b α hroot hα
    (isCompact_range hs) (hmod (gt_mem_nhds (half_pos hε)))
  filter_upwards [hnear] with X hX
  have hsplit (k : K) :
      sphericalXi d (d.expNeg X * s k) =
        sphericalXi d (d.iwasawaNilpotentRemainder X (s k) *
          d.expNeg (X + d.sphericalIncrement z k)) := by
    have hexp : R.exp ((d.projection (s k) - X : d.split) : R.lieAlgebra) =
        d.expNeg (X + d.sphericalIncrement z k) := by
      change R.exp ((d.projection (s k) - X : d.split) : R.lieAlgebra) =
        R.exp ((-(X + -d.projection (s k)) : d.split) : R.lieAlgebra)
      rw [neg_add, neg_neg, sub_eq_add_neg, add_comm]
    rw [expNeg, d.exp_neg_mul_eq_nilpotentRemainder, hexp, sphericalXi_mul_compact]
  have hdiff (k : K) :
      |d.normalizedSphericalLog (X + d.sphericalIncrement z k) - d.normalizedSphericalLog X -
        d.exactIncrementExponent X z k| ≤ ε / 2 := by
    have heq :
        d.normalizedSphericalLog (X + d.sphericalIncrement z k) - d.normalizedSphericalLog X -
            d.exactIncrementExponent X z k =
          Real.log (sphericalXi d (d.expNeg (X + d.sphericalIncrement z k))) -
            Real.log (sphericalXi d (d.iwasawaNilpotentRemainder X (s k) *
              d.expNeg (X + d.sphericalIncrement z k))) := by
      dsimp only [normalizedSphericalLog, exactIncrementExponent]
      rw [map_add, show (k : G) * d.expNeg z = s k from rfl, hsplit]
      ring
    rw [heq, abs_sub_comm]
    exact (d.abs_log_sphericalXi_mul_left_sub_le hR _ _).trans ((hX _ ⟨k, rfl⟩).le)
  have hc : Continuous (fun k => d.exactIncrementExponent X z k) :=
    ((d.rho.continuous_of_finiteDimensional.comp (d.continuous_sphericalIncrement z)).add
      (((continuous_sphericalXi d).comp (continuous_const.mul hs)).log
        (fun _ => (sphericalXi_pos d _).ne'))).sub continuous_const
  have hcf : Continuous (fun k => d.normalizedSphericalLog (X + d.sphericalIncrement z k) -
      d.normalizedSphericalLog X) :=
    (d.continuous_normalizedSphericalLog.comp (continuous_const.add
      (d.continuous_sphericalIncrement z))).sub continuous_const
  have h := abs_logIntegralExp_sub_le dk (d.continuous_sphericalIncrementWeight z)
    (d.sphericalIncrementWeight_pos z) hcf hc hdiff
  rw [d.logIntegral_exactIncrementExponent] at h
  simpa only [Real.dist_eq] using h.trans_lt (half_lt_self hε)

theorem tendstoUniformlyOn_normalizedSphericalLog_sub (hR : R.IsInnerType) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ 𝔫) (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    {l : Filter d.split} (hα : ∀ i, Tendsto (α i) l atTop)
    {S : Set d.split} (hS : IsCompact S) :
    TendstoUniformlyOn (fun X Y => d.normalizedSphericalLog (X + Y) -
      d.normalizedSphericalLog X) 0 l S := by
  let q (Y : d.split) := |d.rho Y| + d.iwasawaLogModulus (d.expNeg Y)
  have hρ : Tendsto (fun Y : d.split => |d.rho Y|) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero, abs_zero] using
      (d.rho.continuous_of_finiteDimensional.abs.continuousAt (x := 0)).tendsto
  have hexp : Tendsto d.expNeg (𝓝 0) (𝓝 1) := by
    simpa only [expNeg, ZeroMemClass.coe_zero, neg_zero, R.exp_zero] using
      (d.continuous_expNeg.continuousAt (x := 0)).tendsto
  have hq : Tendsto q (𝓝 0) (𝓝 0) := by
    simpa only [q, Function.comp_def, add_zero] using
      hρ.add (d.tendsto_iwasawaLogModulus.comp hexp)
  refine symmetricCompactAverageLimit (E := d.split) dk d.sphericalIncrement
    d.sphericalIncrementWeight d.continuous_sphericalIncrement
    d.continuous_sphericalIncrementWeight d.sphericalIncrementWeight_pos
    d.integral_sphericalIncrementWeight (fun z => ⟨1, d.sphericalIncrement_one z⟩)
    (d.integral_sphericalIncrement_reflection hR) l d.normalizedSphericalLog q
    d.abs_normalizedSphericalLog_add_sub_le hq ?_ S hS
  intro x z
  have hi (i : Fin n) : Tendsto (α i) (map (fun X => X + x) l) atTop := by
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, map_add] using
      tendsto_atTop_add_const_right l (α i x) (hα i)
  exact (d.tendsto_sphericalLogMean hR b α hroot hi z).comp tendsto_map

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
