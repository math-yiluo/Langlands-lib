import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyBranch

/-! # Smooth passage through walls away from the noncompact imaginary roots -/

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open ArchOrbital.Chamber
universe u v w p q
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem Walls.isOpen_sector (W : Walls U) (c : Set W.I) : IsOpen (W.sector c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [W.isOpen_regular.mem_nhds hx.1, W.sign_constant hx.1] with y hy he
  exact ⟨hy, he.trans hx.2⟩

namespace Cayley
variable [FiniteDimensional ℝ U]

/-- Open dense regular points suffice for an affine germ on a sector
whose closure contains the center. -/
theorem patch_of_dense {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W : Walls U} {c : Set W.I} {y : U}
    (hc : y ∈ closure (W.sector c)) {M : V →ₗ[ℝ] U} (hM : Function.Surjective M)
    {F : V → ℂ} {f : U → ℂ} {a : ℂ} {s : Set V} (ho : IsOpen s) (hd : Dense s)
    (h : ∀ᶠ z in 𝓝 (0 : V), z ∈ s → y + M z ∈ W.sector c → F z = a * f (y + M z)) :
    Patch F f M y a := by
  let e := fun z => y + M z
  have he : IsOpenMap e := (Homeomorph.addLeft y).isOpenMap.comp
    (M.toContinuousLinearMap.isOpenMap hM)
  have ht : IsOpen (e ⁻¹' W.sector c) := (W.isOpen_sector c).preimage
    (continuous_const.add M.continuous_of_finiteDimensional)
  have h0 : (0 : V) ∈ closure (e ⁻¹' W.sector c) := by
    apply he.preimage_closure_subset_closure_preimage
    simpa [e] using hc
  obtain ⟨T, hT, hTo, hT0⟩ := mem_nhds_iff.mp h
  have h1 := hTo.inter_closure (show (0 : V) ∈ T ∩ closure (e ⁻¹' W.sector c) from ⟨hT0, h0⟩)
  have h2 := closure_minimal (hd.open_subset_closure_inter (hTo.inter ht)) isClosed_closure h1
  refine closure_mono ?_ h2
  rintro z ⟨⟨hz, hc'⟩, hs⟩
  change F =ᶠ[𝓝 z] fun w => a * f (y + M w)
  filter_upwards [hTo.mem_nhds hz, ht.mem_nhds hc', ho.mem_nhds hs] with w hw hw' hw''
  exact hT hw hw'' hw'

open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (H →ₗ[ℝ] ℂ)}

/-- A measured Cartan with a base point on the rho cover. -/
structure Source (R : RealReductiveGroup 𝔸 G) (H : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (H →ₗ[ℝ] ℂ)) where
  connected : R.IsConnectedRealPoints
  cartan : R.IsThetaStableCartan H
  pos : R.IsCartanPositiveSystem H P
  x : R.rhoCover H P
  d : R.IwasawaCoordinates
  μ : Measure R.zeroGroup
  [haar : μ.IsHaarMeasure]
  h : Measure (R.cartanSubgroup H)
  [haarH : h.IsHaarMeasure]
  [right : IsMulRightInvariant h]
  ν : Measure (LeftQuotient (R.cartanSubgroup H))
  compatible : IsCompatible (R.cartanSubgroup H) μ h ν

namespace Source
attribute [local instance] haar haarH right
variable (T : Source R H P) {W : Walls U} {c d : Set W.I} {a : ℂ} {f g : U → ℂ}
  {M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U} {φ : R.zeroGroup → ℂ}
  {v : U} {X : R.cartanZeroLieAlgebra H}

def ray (X : R.cartanZeroLieAlgebra H) (t : ℝ) : R.rhoCover H P :=
  T.x * R.rhoCoverExp T.connected T.cartan T.pos (t • X)

/-- No noncompact imaginary root singular at the base is tangent to the ray. -/
def Avoids (X : R.cartanZeroLieAlgebra H) : Prop :=
  ∀ β ∈ P, R.IsNoncompactImaginaryCartanRoot H β →
    (R.cartanRootCharacter H β T.x.val.1 : ℂ) = 1 → β (R.cartanZeroToCartan H X) ≠ 0

theorem tends (X : R.cartanZeroLieAlgebra H) :
    Tendsto (fun t : ℝ => t • X) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using h.smul (tendsto_const_nhds (x := X))

theorem regular (h : T.Avoids X) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), T.ray X t ∈ R.rhoCoverNoncompactRegularSet H P := by
  obtain ⟨ρ, hp, hρ⟩ := exists_ball_chartRoot T.x
  filter_upwards [(tends X).eventually (Metric.ball_mem_nhds _ hp), self_mem_nhdsWithin]
    with t ht ht0 β hβ hn he
  rw [ray, cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot T.connected T.cartan T.pos _ hβ,
    chartRoot_eq_one_iff hρ ht hβ, chartRoot_zero, map_smul, map_smul] at he
  exact h β hβ hn he.1 ((smul_eq_zero.mp he.2).resolve_left (ne_of_gt ht0))

set_option maxHeartbeats 1200000

theorem patch (hX : M X = v) (hM : Function.Surjective M) (hc : v ∈ closure (W.sector c))
    (h : SectorValue T.connected T.cartan T.pos T.x T.ν φ M W c a f)
    {E : R.rhoCover H P → ℂ} (he : ∀ y ∈ R.rhoCoverRegularSet H P,
      E y = R.invariantIntegral H P T.ν φ y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Patch
      (fun z => E (T.ray X t * R.rhoCoverExp T.connected T.cartan T.pos z)) f M (t • v) a := by
  unfold SectorValue at h
  filter_upwards [(tends X).eventually h.eventually_nhds, self_mem_nhdsWithin] with t ht ht0
  have ho : Continuous (fun z => T.ray X t * R.rhoCoverExp T.connected T.cartan T.pos z) :=
    continuous_const.mul (R.continuous_rhoCoverExp T.connected T.cartan T.pos)
  apply patch_of_dense (Walls.smul_sector_closure ht0 hc) hM
    (isOpen_rhoCoverRegularSet.preimage ho)
    (dense_rhoCoverRegularSet_preimage_expChart T.connected T.cartan T.pos _)
  have h1 : Tendsto (fun z => t • X + z) (𝓝 0) (𝓝 (t • X)) := by
    simpa using (tendsto_const_nhds (x := t • X)).add (tendsto_id (x := 𝓝 (0 : R.cartanZeroLieAlgebra H)))
  filter_upwards [h1.eventually ht] with z hz hr hs
  dsimp only at hz
  rw [mul_rhoCoverExp_add T.connected T.cartan T.pos, map_add, map_smul, hX] at hz
  exact (he _ hr).trans (hz hr hs)

/-- The two chamber expressions have identical derivatives along the ray
at all sufficiently small positive parameters for each fixed order. -/
theorem equal (hr : T.Avoids X) (hX : M X = v) (hM : Function.Surjective M)
    (hc : v ∈ closure (W.sector c)) (hd : v ∈ closure (W.sector d))
    (hφ : R.schwartzSpace T.d φ) (ha : a ≠ 0)
    (hc' : SectorValue T.connected T.cartan T.pos T.x T.ν φ M W c a f)
    (hd' : SectorValue T.connected T.cartan T.pos T.x T.ν φ M W d a g)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), iteratedFDeriv ℝ n f (t • v) = iteratedFDeriv ℝ n g (t • v) := by
  obtain ⟨E, hs, he⟩ := (invariantIntegralRegularity 𝔸 G R T.connected H T.cartan P T.pos
    T.d T.μ T.h T.ν T.compatible).2.2.2.2.1 φ hφ
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.smul (tendsto_const_nhds (x := v))
  filter_upwards [T.regular hr, T.patch hX hM hc hc' he, T.patch hX hM hd hd' he,
      ht.eventually ((contDiffAt_infty.mp hf n).eventually (by simp)),
      ht.eventually ((contDiffAt_infty.mp hg n).eventually (by simp))] with t hreg hp hq hft hgt
  have hE := (isRhoCoverSmoothOn_iff T.connected T.cartan T.pos).mp hs _ hreg
  ext u
  choose y hy using fun i => hM (u i)
  have h := (hp.derivative (contDiffAt_infty.mp hE n) hft y).symm.trans
    (hq.derivative (contDiffAt_infty.mp hE n) hgt y)
  rw [show M ∘ y = u from funext hy] at h
  exact mul_left_cancel₀ ha h

end Source
end Cayley
end Langlands.Endoscopy.GeometricTransfer
