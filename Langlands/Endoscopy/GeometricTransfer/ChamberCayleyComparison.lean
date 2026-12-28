import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyTrace
import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyRay

/-! # Comparing chamber functions by regular orbital integrals at a Cayley wall -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Wall
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open ArchOrbital.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (L : Wall R H H' P P') (B : EllipticFamily charts) (x : A.Q) (v : U) (f g : U → ℂ)

/-- Coordinate identifications of three regular orbital integrals. The two
original sides have the same normalization. On the transformed Cartan only
one side of the split wall is used. -/
structure Comparison where
  φ : R.zeroGroup → ℂ
  schwartz : R.schwartzSpace L.d φ
  y : R.rhoCover H' P'
  X : R.cartanZeroLieAlgebra H'
  ray : L.OnRay y X
  M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U
  onto : Function.Surjective M
  a : ℂ
  nonzero : a ≠ 0
  source : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H),
    let p := L.s t * R.rhoCoverExp L.connected L.cartan L.pos z
    p ∈ R.rhoCoverRegularSet H P →
      R.invariantIntegral H P L.ν φ p = a * (if 0 < L.axis z then f else g) (t • v + M z)
  d : D
  outside : B.Outside d
  N : R.cartanZeroLieAlgebra H' →ₗ[ℝ] (charts d).E
  b : ℂ
  coord : ℝ → (charts d).E
  small : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖coord t‖ ≤ t
  side : R.cartanZeroLieAlgebra H' →L[ℝ] ℝ
  positive : 0 < side L.split
  target : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H'),
    let p := L.z t * R.rhoCoverExp L.connected L.cartan' L.pos' z
    p ∈ R.rhoCoverRegularSet H' P' → 0 < side z →
      R.invariantIntegral H' P' L.ν' φ p = b * (charts d).extend x (coord t + N z)

set_option maxHeartbeats 1500000

/-- Both directions of the original normal pass through regular points. -/
theorem regular_normal : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 →
    L.s t * R.rhoCoverExp L.connected L.cartan L.pos (r • L.T) ∈ R.rhoCoverRegularSet H P := by
  filter_upwards [L.simple] with t ht
  obtain ⟨b, D, _, _, _, _, hb⟩ := cayleySignedDenominator 𝔸 G R L.connected H L.cartan
    L.α L.imaginary L.T L.Y L.V L.normal L.plane L.bracket H' L.split L.project L.kernel
    L.vector L.formula L.cartan' P L.pos (L.s t) ht.1 ht.2.1 P' L.pos' (L.z t) ht.2.2.1 ht.2.2.2
  have hz : Tendsto (fun r : ℝ => ((0 : R.cartanZeroLieAlgebra H), r)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hz.eventually hb] with r hr hr0
  simpa using (hr hr0).1

variable {L B x v f g}
namespace Comparison
variable (C : L.Comparison B x v f g) {F : L.Test}

private theorem faces_aux {l : Filter ℝ} (hl : l ≤ 𝓝 0) {k : U → ℂ}
    (hk : ∀ᶠ r in l, r ≠ 0 ∧ (if 0 < r then f else g) = k) (hF : F.f = C.φ) :
    Side F l C.M v C.a k := by
  have ht : Tendsto (fun r : ℝ => r • L.T) l (𝓝 0) := by
    simpa using (tendsto_id.mono_left hl).smul (tendsto_const_nhds (x := L.T))
  have ha : L.axis L.T = 1 := L.normal
  have hc := L.axis.continuous_of_finiteDimensional
  have ho := (isOpen_rhoCoverRegularSet (R := R) (h := H) (P := P))
  filter_upwards [C.source, L.regular_normal] with t he hr
  filter_upwards [ht.eventually he.eventually_nhds, hk, hr.filter_mono hl] with r hh hkr hreg
  have hs : ∀ᶠ z in 𝓝 (r • L.T), (if 0 < L.axis z then f else g) = k := by
    rw [← hkr.2]
    rcases lt_or_gt_of_ne hkr.1 with hn | hp
    · have hneg : L.axis (r • L.T) < 0 := by simpa [ha] using hn
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with z hz
      rw [ite_eq_right (not_lt.mpr (le_of_lt hz)), ite_eq_right hn.not_gt]
    · have hpos : 0 < L.axis (r • L.T) := by simpa [ha] using hp
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
      rw [ite_eq_left hz, ite_eq_left hp]
  have hcont : Continuous (fun z => L.s t * R.rhoCoverExp L.connected L.cartan L.pos z) :=
    continuous_const.mul (R.continuous_rhoCoverExp L.connected L.cartan L.pos)
  filter_upwards [hh, hs, hcont.continuousAt.eventually (ho.eventually_mem (hreg hkr.1))]
    with z hz hzs hzr
  rw [hF, hz hzr, hzs]

theorem faces (hF : F.f = C.φ) : Faces F C.M v C.a f g where
  right := C.faces_aux nhdsWithin_le_nhds (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨ne_of_gt hr, ite_eq_left hr⟩) hF
  left := C.faces_aux nhdsWithin_le_nhds (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨ne_of_lt hr, ite_eq_right (not_lt.mpr (le_of_lt hr))⟩) hF

theorem patch (hF : F.f = C.φ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Patch
    (fun z => F.extend (L.z t * R.rhoCoverExp L.connected L.cartan' L.pos' z))
    ((charts C.d).extend x) C.N (C.coord t) C.b := by
  have ht : Tendsto (fun r : ℝ => r • L.split) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.smul (tendsto_const_nhds (x := L.split))
  have ho := (isOpen_rhoCoverRegularSet (R := R) (h := H') (P := P'))
  filter_upwards [C.target, L.regular_split] with t he hr
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [ht.eventually he.eventually_nhds, hr, self_mem_nhdsWithin] with r hh hreg hr0
  have hs : 0 < C.side (r • L.split) := by
    rw [map_smul, smul_eq_mul]
    exact mul_pos hr0 C.positive
  have hcont : Continuous (fun z => L.z t * R.rhoCoverExp L.connected L.cartan' L.pos' z) :=
    continuous_const.mul (R.continuous_rhoCoverExp L.connected L.cartan' L.pos')
  change _ =ᶠ[𝓝 (r • L.split)] _
  filter_upwards [hh, C.side.continuous.continuousAt.eventually (lt_mem_nhds hs),
    hcont.continuousAt.eventually (ho.eventually_mem hreg)] with z hz hzs hzr
  rw [F.agrees _ hzr, hF, hz hzr hzs]

include C in
theorem words (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (n : ℕ) (u : Fin n → U) : B.Word x (fun t =>
      iteratedFDeriv ℝ n f (t • v) u - iteratedFDeriv ℝ n g (t • v) u) := by
  obtain ⟨F, hF⟩ := L.exists_test C.φ C.schwartz
  have hw := transformed F C.outside C.N C.b C.coord C.small (C.patch hF)
  exact (C.faces hF).words hf hg C.onto C.nonzero (C.ray.word F hw) n u

end Comparison
end Langlands.Endoscopy.GeometricTransfer.Cayley.Wall
