import Langlands.Stabilization.Ordinary.Spectral.TowerDecay
import Langlands.Stabilization.Ordinary.Spectral.EllipticHeights
import Langlands.Stabilization.Ordinary.Spectral.EpsilonHeightSupport
import Langlands.Stabilization.Local.InducedSpectrumProof
import Langlands.Stabilization.Local.Schwartz.RationalityProof

/-! # Logarithmic estimates from elliptic and induced transfer expansions -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open Module MeasureTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.HarmonicAnalysis
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Spectral Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Local.Twisted Langlands.Stabilization.Local.WeightedPadic
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EndoscopicSpectrum
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

universe v w z

variable {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- Rapid decrease tested by each real linear form, without a norm on `V`. -/
def decreasingSequences (Λ : AddSubgroup V) : Submodule ℂ (Λ → ℂ) where
  carrier := {c | RapidlyDecreasing c}
  zero_mem' := rapidlyDecreasing_zero
  add_mem' := fun ha hb => RapidlyDecreasing.add ha hb
  smul_mem' := by
    intro z c hc l k
    obtain ⟨A, hA⟩ := hc l k
    refine ⟨‖z‖ * A, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : LeviTransfers L} {e : HeightImage M.α ≃+ Λ}
  {κ : Type z} {r : κ → V} {q : (sourceChart M).almost.Q} {T : Dist M.tests}

theorem rapid_ellipticExpansion (A : EllipticExpansion E e r q T) :
    RapidlyDecreasing (Λ := Λ) (fun x => T ((sourceChart M).component (e.symm x) q)) := by
  have he : (fun x => T ((sourceChart M).component (e.symm x) q)) =
      fun x => ∑ j, A.π j (A.Φ j x.val) := by
    funext x
    have h := congrArg (fun u : Dist M.tests => u ((sourceChart M).component (e.symm x) q)) A.eq
    dsimp only [traceSum] at h
    erw [LinearMap.sum_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have hj := A.matched j (e.symm x)
    rw [e.apply_symm_apply] at hj
    erw [hj]
    rfl
  rw [he]
  apply rapid_sum_height
  intro j
  exact rapid_restrict_height (A.spectrum j).1
    (fun x y h => congrArg (fun v => A.π j (A.Φ j v)) h)
    (fun x hx => by rw [A.support j _ hx, map_zero])

omit [CharZero F] in
theorem rapid_projectedTerm {c : Λ → ℂ} (h : ProjectedTerm M e r c) : RapidlyDecreasing c := by
  obtain ⟨R, U, W, _, _, Γ, a, P, J, s, _, _, _, T, v, f, Z, b, K, hinj, ho, hf, hc, rfl⟩ := h
  let B := ((Twisted.chart R).reindex a).orb
  rw [funext (fun x => P.slice_push K hinj ho (hf x) T)]
  refine P.push_rapid K hinj ?_ hc.1
  intro y hy
  have hz : B.component y v = 0 := by
    apply (orbitalQuotient B.compact).2
    intro i
    erw [Langlands.Stabilization.Geometric.eval_component B, map_zero]
    by_cases hi : B.ht i = y
    · have hk : b (B.ht i) ∉ K := by rw [hi]; exact hy
      erw [ho i hk, mul_zero]
    simp [HeightChart.point, hi]
  change T (B.component y v) = 0
  erw [hz, map_zero]

theorem rapid_spectralExpansion (hΛ : FullLattice Λ) (h : SpectralExpansion E e r q T) :
    RapidlyDecreasing (classCoefficient (sourceChart M) T q) := by
  let c := fun x : Λ => T ((sourceChart M).component (e.symm x) q)
  have hc : RapidlyDecreasing c := by
    rcases h with h | h
    · obtain ⟨A⟩ := h
      exact rapid_ellipticExpansion A
    · exact show c ∈ decreasingSequences Λ from Submodule.span_le.mpr
        (show {a | ProjectedTerm M e r a} ⊆ decreasingSequences Λ from fun _ ha =>
          rapid_projectedTerm ha) h
  have hd := rapid_from_full_lattice hΛ e hc
  simp only [c, e.symm_apply_apply] at hd
  exact hd

omit [CharZero F] in
theorem source_schwartz_span {π : Set (Dist M.tests)}
    (h : IsSchwartzClass (sourceChart M) π q) (ht : T ∈ Submodule.span ℂ π) :
    RapidlyDecreasing (classCoefficient (sourceChart M) T q) := by
  let A : Dist M.tests →ₗ[ℂ] HeightImage M.α → ℂ :=
    LinearMap.pi fun y => LinearMap.applyₗ (R := ℂ) ((sourceChart M).component y q)
  have hs : π ⊆ (decreasingSequences (HeightImage M.α)).comap A := fun t ht => h t ht
  exact Submodule.span_le.mpr hs ht

variable {N : Type} [PartialOrder N] [Fintype N] [OrderBot N] [OrderTop N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M} {D : PointFamily.{v} U}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
  {Y : CharacterTower H} {O : OrdinaryMaps H} {t : LocalTriplet X} {C : ComparisonInputs t L}
  {P : PointMeasures D} {A : StableCoordinates M} (R : MeasuredPair.{v,w} C A P O)
  {a : HeightImage (G ⊥).α ≃+ Λ} {χ : Y.I ⊥ → Dist M.tests}
  (B : StableCoordinates X)

theorem schwartz_measured_epsilon (hΛ : FullLattice Λ) (hY : Y.Represents O)
    (hs : smoothWeightsAt Y ⊥) (hχ : R.Aligned Y e a χ)
    (hε : Realizes (Twisted.chart M) X.tests A.coord.index B.coord.index
      (Twisted.exceptional t B.coord.P.value) L.L.regular C.invariant.integral (C.E.integral C.stable)
      A.coord.param R.difference (Twisted.epsilon C B.coord))
    (f : Twisted.tests t B.coord.P.value) (π : Set (Dist M.tests))
    (hπ : ∀ T ∈ π, T ∈ Submodule.span ℂ (Set.range χ) ∧
      T ∈ Submodule.span ℂ {t | SpectralExpansion C.E e r (R.endoscopicClass f.val) t}) :
    IsSchwartzClass (sourceChart M) π (Twisted.epsilon C B.coord f) := by
  apply (epsilon_schwartz_iff_theta (sourceChart X) (sourceChart M) hε π f).mpr
  have he : R.difference f.val = R.theta f.val - R.endoscopicClass f.val := by
    simp only [MeasuredPair.difference, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
    rfl
  erw [he]
  refine (heightClasses (sourceChart M) (AddEquiv.refl (HeightImage M.α)) π).sub_mem ?_ ?_
  · intro T hT
    exact source_schwartz_span (schwartz_measured_theta Y hY R hs hχ f.val) (hπ T hT).1
  · intro T hT
    exact source_schwartz_span (fun _ h => rapid_spectralExpansion hΛ h) (hπ T hT).2

end Langlands.Stabilization.Ordinary.Spectral
