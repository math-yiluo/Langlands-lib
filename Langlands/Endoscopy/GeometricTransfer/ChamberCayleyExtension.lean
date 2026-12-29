import Langlands.Endoscopy.GeometricTransfer.ChamberCone
import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyChoices
import Langlands.Representation.RealReductive.RhoCoverOneSidedLimits

/-! # Sector extensions of the invariant integral -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Source
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup ChamberExtension
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] haar haarH right
universe p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} (T : Source R H P)

open Langlands.Analysis
open scoped ENNReal NNReal

/-- A smooth sector extension agrees locally with the imaginary-regular
continuation and therefore with the invariant integral at regular points. -/
structure Extension (T : Source R H P) (φ : R.zeroGroup → ℂ) (c : Set T.imaginaryWalls.I) where
  orbital : R.rhoCover H P → ℂ
  regular : R.IsRhoCoverSmoothOn H P (R.rhoCoverImaginaryRegularSet H P) orbital
  agrees : ∀ y ∈ R.rhoCoverRegularSet H P, orbital y = R.invariantIntegral H P T.ν φ y
  value : R.cartanZeroLieAlgebra H → ℂ
  smooth : BoundedSmooth univ value
  sector : value =ᶠ[𝓝[T.imaginaryWalls.sector c] 0]
    fun z => orbital (T.x * R.rhoCoverExp T.connected T.cartan T.pos z)

variable {φ : R.zeroGroup → ℂ} {c : Set T.imaginaryWalls.I}

set_option maxHeartbeats 1200000

private theorem word_bound (hφ : R.schwartzSpace T.d φ) {E : R.rhoCover H P → ℂ}
    (hE : R.IsRhoCoverSmoothOn H P (R.rhoCoverImaginaryRegularSet H P) E)
    (he : ∀ y ∈ R.rhoCoverRegularSet H P, E y = R.invariantIntegral H P T.ν φ y)
    (word : List (R.cartanZeroLieAlgebra H)) : ∃ K : ℝ,
    ∀ y ∈ R.rhoCoverImaginaryRegularSet H P, ‖R.rhoCoverIteratedDerivative H P word E y‖ ≤ K := by
  obtain ⟨C, n, l, r, s, hC⟩ := (invariantIntegralRegularity 𝔸 G R T.connected H T.cartan P T.pos
    T.d T.μ T.h T.ν T.compatible).2.2.1 word 0 le_rfl
  exact exists_norm_le_of_rhoCoverSchwartzSeminorm_lt_top (lt_of_le_of_lt (hC φ hφ E hE he)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.mpr
      fun i _ => schwartzDerivativeSeminorm_lt_top hφ _ _ _)))

private theorem chart_bounds (hφ : R.schwartzSpace T.d φ) {E : R.rhoCover H P → ℂ}
    (hE : R.IsRhoCoverSmoothOn H P (R.rhoCoverImaginaryRegularSet H P) E)
    (he : ∀ y ∈ R.rhoCoverRegularSet H P, E y = R.invariantIntegral H P T.ν φ y)
    {U : Set (R.cartanZeroLieAlgebra H)} (hu : IsOpen U)
    (hmem : ∀ z ∈ U, T.x * R.rhoCoverExp T.connected T.cartan T.pos z ∈
      R.rhoCoverImaginaryRegularSet H P) :
    BoundedSmooth U (fun z => E (T.x * R.rhoCoverExp T.connected T.cartan T.pos z)) := by
  classical
  have hs : ContDiffOn ℝ ∞ (fun z => E (T.x * R.rhoCoverExp T.connected T.cartan T.pos z)) U :=
    fun z hz => (contDiffAt_mul_rhoCoverExp T.connected T.cartan T.pos hE T.x
      (hmem z hz)).contDiffWithinAt
  refine ⟨hs, fun n => ?_⟩
  let b := Module.finBasis ℝ (R.cartanZeroLieAlgebra H)
  choose K hK using fun r : Fin n → Fin (Module.finrank ℝ (R.cartanZeroLieAlgebra H)) =>
    T.word_bound hφ hE he (List.ofFn fun i => b (r i))
  have hk : 0 ≤ ∑ r, |K r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, fun z hz => norm_le_of_forall_basis_le b _ hk fun r => ?_⟩
  rw [← lineDerivWord_ofFn hu hs n _ z hz,
    ← rhoCoverIteratedDerivative_mul_rhoCoverExp T.connected T.cartan T.pos]
  exact (hK r _ (hmem z hz)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun r => |K r|) (fun r _ => abs_nonneg _) (Finset.mem_univ r)))

theorem extension (hφ : R.schwartzSpace T.d φ) (c : Set T.imaginaryWalls.I) :
    Nonempty (T.Extension φ c) := by
  obtain ⟨E, hE, he⟩ := (invariantIntegralRegularity 𝔸 G R T.connected H T.cartan P T.pos
    T.d T.μ T.h T.ν T.compatible).2.1 φ hφ
  obtain ⟨U, hu, ho, h0⟩ := mem_nhds_iff.mp T.imaginary_regular_iff
  have hs := T.chart_bounds hφ hE he ((T.imaginaryWalls.sector_open c).inter ho)
    (fun z hz => (hu hz.2).mpr hz.1.1)
  obtain ⟨g, hg, hge⟩ := T.imaginaryWalls.extend_sector c ho h0 hs
  exact ⟨⟨E, hE, he, g, hg, hge⟩⟩

namespace Extension
variable {T} (E : T.Extension φ c)

theorem contDiff : ContDiff ℝ ∞ E.value := contDiffOn_univ.mp E.smooth.smooth

theorem sectorValue : SectorValue T.connected T.cartan T.pos T.x T.ν φ LinearMap.id
    T.imaginaryWalls c 1 E.value := by
  have h := eventually_nhdsWithin_iff.mp E.sector
  filter_upwards [h] with z hz
  intro y hy hc
  rw [one_mul, ← E.agrees y hy]
  exact (hz hc).symm

/-- Every Taylor coefficient at the origin is the limit of the corresponding
rho-cover derivative along any ray in the sector. -/
theorem tendsto_word (v : T.imaginaryWalls.sector c) (n : ℕ)
    (w : Fin n → R.cartanZeroLieAlgebra H) :
    Tendsto (fun t : ℝ => R.rhoCoverIteratedDerivative H P (List.ofFn w) E.orbital
      (T.x * R.rhoCoverExp T.connected T.cartan T.pos (t • v.val))) (𝓝[>] 0)
      (𝓝 (iteratedFDeriv ℝ n E.value 0 w)) := by
  obtain ⟨U, hu, ho, h0⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp E.sector)
  have he : EqOn E.value (fun z => E.orbital (T.x * R.rhoCoverExp T.connected T.cartan T.pos z))
      (T.imaginaryWalls.sector c ∩ U) := fun _ hz => hu hz.2 hz.1
  have hlim : Tendsto (fun t : ℝ => iteratedFDeriv ℝ n E.value (t • v.val) w) (𝓝[>] 0)
      (𝓝 (iteratedFDeriv ℝ n E.value 0 w)) :=
    ((continuous_eval_const w).comp (E.contDiff.continuous_iteratedFDeriv (by simp))).continuousAt.tendsto.comp
      (Source.tends v.val)
  refine hlim.congr' ?_
  filter_upwards [(Source.tends v.val).eventually (ho.mem_nhds h0), self_mem_nhdsWithin] with t ht hp
  have hz := (T.imaginaryWalls.sector_open c).inter ho |>.mem_nhds
    (show t • v.val ∈ T.imaginaryWalls.sector c ∩ U from ⟨Walls.smul_sector hp v.property, ht⟩)
  rw [rhoCoverIteratedDerivative_mul_rhoCoverExp T.connected T.cartan T.pos,
    ← lineDerivWord_ofFn isOpen_univ E.smooth.smooth n w _ (mem_univ _)]
  exact (lineDerivWord_eventuallyEq (List.ofFn w) (he.eventuallyEq_of_mem hz)).eq_of_nhds

end Extension
end Langlands.Endoscopy.GeometricTransfer.Cayley.Source
