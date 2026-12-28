import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyPole
import Langlands.Analysis.Local.QuotientMass
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.SliceSchwartzTest
import Langlands.Representation.RealReductive.CartanRegularFactors
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A reference test for the transformed Cartan -/

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ContDiff Manifold
open private smooth_and_compact_mixedInvariantDerivative nu_lt_top_of_compactSupport from
  Langlands.Representation.RealReductive.SliceSchwartzTest
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Wall
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] haar haarH haarH' right right'
universe p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}
  (L : Wall R H H' P P')

set_option maxHeartbeats 1600000

/-- A test with nonnegative real part and value one on a neighborhood. -/
theorem exists_cutoff (a : R.zeroGroup) :
    ∃ F : L.Test, (∀ g, 0 ≤ (F.f g).re) ∧ ∀ᶠ g in 𝓝 a, F.f g = 1 := by
  have hI := connectedRealPointsInnerType 𝔸 G R L.connected
  let S := R.zeroReductive hI
  let := S.expChartedSpace
  let := S.lieGroup ∞
  have := S.t2Space
  have := S.secondCountableTopology
  have : LocallyCompactSpace R.zeroGroup := ChartedSpace.locallyCompactSpace S.lieAlgebra _
  obtain ⟨K, hK, ha⟩ := exists_compact_mem_nhds a
  obtain ⟨φ, h1, h0, hp⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, S.lieAlgebra) (n := ⊤) (isClosed_singleton (x := a))
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr ha))
  let f := fun g : R.zeroGroup => (φ g : ℂ)
  have hs : ContMDiff 𝓘(ℝ, S.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f :=
    Complex.ofRealCLM.contDiff.contMDiff.comp φ.contMDiff
  have hc : HasCompactSupport f := HasCompactSupport.intro hK (by
    intro g hg
    simp [f, h0 g hg])
  have hf : R.schwartzSpace L.d f := by
    refine ⟨R.isSmoothOnZeroGroup_of_contMDiff hI hs, ?_⟩
    intro left right r hr
    obtain ⟨hF, hcomp⟩ := smooth_and_compact_mixedInvariantDerivative R hI hs hc left right
    exact nu_lt_top_of_compactSupport hF.continuous hcomp L.d hr
  obtain ⟨F, hF⟩ := L.exists_test f hf
  refine ⟨F, ?_⟩
  rw [hF]
  refine ⟨fun g => (hp g).1, ?_⟩
  rw [nhdsSet_singleton] at h1
  filter_upwards [h1] with g hg
  simp [f, hg]

/-- A single open set in the quotient contributes at least its mass to
all convergent orbital integrals sufficiently near the specified point. -/
theorem orbital_lower (a : R.zeroGroup) (F : L.Test) (hp : ∀ g, 0 ≤ (F.f g).re)
    (ha : ∀ᶠ g in 𝓝 a, F.f g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 a, b ∈ R.cartanSubgroup H' →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup H') b F.f) L.ν' →
      δ ≤ ‖cartanOrbitalIntegral H' L.ν' b F.f‖ := by
  have := R.locallyCompactSpace_zeroGroup
  let Q := leftQuotientMap (R.cartanSubgroup H')
  have hQ := leftQuotient_isOpenQuotientMap (R.cartanSubgroup H')
  have hcont : Continuous (fun p : R.zeroGroup × R.zeroGroup => p.2⁻¹ * p.1 * p.2) :=
    (continuous_snd.inv.mul continuous_fst).mul continuous_snd
  have h : Tendsto (fun p : R.zeroGroup × R.zeroGroup => p.2⁻¹ * p.1 * p.2)
      (𝓝 (a, 1)) (𝓝 a) := by
    simpa using (hcont.continuousAt (x := (a, 1))).tendsto
  obtain ⟨U, hu, V, hv, huv⟩ := mem_nhds_prod_iff.mp (h ha)
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : R.zeroGroup)
  let W := interior (V ∩ K)
  let B := Q '' W
  have hb : IsOpen B := hQ.isOpenMap _ isOpen_interior
  have hne : B.Nonempty := ⟨Q 1, 1, mem_interior_iff_mem_nhds.mpr (inter_mem hv h1), rfl⟩
  let : L.ν'.Regular := L.compatible'.regular
  let : L.ν'.IsOpenPosMeasure := L.compatible'.isOpenPosMeasure
  have hfin : L.ν' B < ⊤ := (measure_mono (image_mono (show W ⊆ K from
    interior_subset.trans inter_subset_right))).trans_lt (hK.image hQ.continuous).measure_lt_top
  refine ⟨L.ν'.real B, ENNReal.toReal_pos (hb.measure_pos _ hne).ne' hfin.ne, ?_⟩
  filter_upwards [hu] with b hbu hbc hi
  have hz : R.cartanSubgroup H' ≤ Subgroup.centralizer {b} := fun _ hx =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup L.connected L.cartan'.1 hx hbc).eq
  let O := centralizingOrbitFunction (R.cartanSubgroup H') b F.f
  have he : ∀ y ∈ B, (O y).re = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hh : F.f (x⁻¹ * b * x) = 1 := huv (show (b, x) ∈ U ×ˢ V from
      ⟨hbu, (interior_subset hx).1⟩)
    rw [show O (Q x) = _ from centralizingOrbitFunction_mk hz F.f x, hh, Complex.one_re]
  have hn : ∀ y, 0 ≤ (O y).re := by
    intro y
    induction y using Quotient.inductionOn with
    | h x =>
      change 0 ≤ (O (Q x)).re
      rw [show O (Q x) = _ from centralizingOrbitFunction_mk hz F.f x]
      exact hp _
  calc
    L.ν'.real B = ∫ _ in B, (1 : ℝ) ∂L.ν' := by simp
    _ = ∫ y in B, (O y).re ∂L.ν' := setIntegral_congr_fun hb.measurableSet (fun y hy => (he y hy).symm)
    _ ≤ ∫ y, (O y).re ∂L.ν' := setIntegral_le_integral hi.re (Eventually.of_forall hn)
    _ = (∫ y, O y ∂L.ν').re := integral_re hi
    _ ≤ _ := Complex.re_le_norm _

local notation "C'" => R.rhoCover H' P'

/-- The reference test controls the unsigned denominator at all regular points
near `y`, including when `y` itself lies on several root hyperplanes. -/
def Reference (y : R.rhoCover H' P') (F : L.Test) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 y, x ∈ R.rhoCoverRegularSet H' P' →
    δ * ‖R.weylDenominator H' P' x‖ ≤ ‖F.extend x‖

private theorem sign_norm (s : SignType) (hs : (s : ℝ) ≠ 0) : ‖((s : ℝ) : ℂ)‖ = 1 := by
  cases s <;> simp_all

theorem exists_reference (y : R.rhoCover H' P') : ∃ F : L.Test, L.Reference y F := by
  let p : C' → R.zeroGroup := fun x => x.val.1.val
  have hp : Continuous p := continuous_subtype_val.comp continuous_subtype_val.fst
  obtain ⟨F, hF, h1⟩ := L.exists_cutoff (p y)
  obtain ⟨δ, hd, hb⟩ := L.orbital_lower (p y) F hF h1
  refine ⟨F, δ, hd, ?_⟩
  filter_upwards [hp.continuousAt.eventually hb] with x hx hr
  have hi := (invariantIntegralRegularity 𝔸 G R L.connected H' L.cartan' P' L.pos'
    L.d L.μ L.h' L.ν' L.compatible').1 F.f F.schwartz x hr
  have hreg := isRegular_of_mem_rhoCoverRegularSet L.connected L.cartan' L.pos'
    (fun _ => R.finrank_cartanRootSpace_eq_one L.cartan') hr
  have hs : ‖(R.realRootSign H' P' x.val.1 : ℂ)‖ = 1 :=
    sign_norm _ (R.realRootSign_ne_zero_of_isRegular L.connected L.cartan' P' x.val.1 hreg)
  rw [F.agrees x hr, invariantIntegral, norm_mul, norm_mul, hs, one_mul, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hx x.val.1.2 hi) (norm_nonneg _)

variable {L} {c : ℝ → ℂ}

/-- It suffices to bound the denominator along one regular choice of point
on each shrinking segment. -/
theorem Factor.pole_of_denominator (hc : L.Factor c) {y : R.rhoCover H' P'} {r : ℝ → ℝ}
    (hy : Tendsto (fun t => L.along t (r t)) (𝓝[>] 0) (𝓝 y))
    {ε : ℝ} {n : ℕ} (he : 0 < ε)
    (hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), r t ∈ Icc 0 t ∧ L.along t (r t) ∈ R.rhoCoverRegularSet H' P' ∧
      ε * t ^ n ≤ ‖R.weylDenominator H' P' (L.along t (r t))‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ n * ‖c t‖ ≤ K := by
  obtain ⟨F, δ, hd, hb⟩ := L.exists_reference y
  apply hc.pole F (mul_pos hd he)
  filter_upwards [hr, hy.eventually hb] with t ht h
  refine ⟨r t, ht.1, ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht.2.2 hd.le).trans (h ht.2.1)

end Langlands.Endoscopy.GeometricTransfer.Cayley.Wall
