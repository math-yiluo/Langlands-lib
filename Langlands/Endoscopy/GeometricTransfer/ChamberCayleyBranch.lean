import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyNeighborhood

/-! # Comparison on a transformed sector after rescaling a wall ray -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open ArchOrbital.Chamber
universe u v w p q
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Walls
variable {W : Walls U} {v : U} {c : Set W.I} {r : ℝ}

theorem smul_simple (hr : 0 < r) (hv : v ∈ W.simple) : r • v ∈ W.simple := by
  simpa only [simple, regular, mem_ofPred_eq, map_smul, smul_eq_mul, ne_eq,
    mul_eq_zero, hr.ne', false_or] using hv

theorem smul_sector (hr : 0 < r) (hv : v ∈ W.sector c) : r • v ∈ W.sector c := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact mul_ne_zero hr.ne' (hv.1 j)
  · rw [← hv.2]
    ext j
    change 0 < W.form j (r • v) ↔ 0 < W.form j v
    rw [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left hr]

theorem smul_sector_closure (hr : 0 < r) (hv : v ∈ closure (W.sector c)) :
    r • v ∈ closure (W.sector c) := by
  have h : MapsTo (fun z => r • z) (W.sector c) (W.sector c) := fun _ hz => smul_sector hr hz
  exact h.closure (continuous_const_smul r) hv

end Walls

namespace Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}
  {B : EllipticFamily charts} {L : Wall R H H' P P'}

namespace Wall

theorem dilation {r : ℝ} (hr : 0 < r) : Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.mul_const r
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ht hr

/-- Change the parametrization simultaneously on both Cartans. -/
def rescale (L : Wall R H H' P P') {r : ℝ} (hr : 0 < r) : Wall R H H' P P' :=
  { L with
    s := fun t => L.s (t * r)
    z := fun t => L.z (t * r)
    simple := (dilation hr).eventually L.simple }

theorem OnRay.rescale {y : R.rhoCover H' P'} {X : R.cartanZeroLieAlgebra H'}
    (h : L.OnRay y X) {r : ℝ} (hr : 0 < r) : (L.rescale hr).OnRay y (r • X) := by
  filter_upwards [(dilation hr).eventually h] with t ht
  rw [smul_smul]
  exact ht

/-- A sector of the transformed Cartan incident on the ray on the side of
the split vector. Its values are read in an outside chart. -/
structure Branch (L : Wall R H H' P P') (B : EllipticFamily charts)
    (X : R.cartanZeroLieAlgebra H') where
  d : D
  outside : B.Outside d
  N : R.cartanZeroLieAlgebra H' →ₗ[ℝ] (charts d).E
  W : Walls (R.cartanZeroLieAlgebra H')
  i : W.I
  c : Set W.I
  simple : X ∈ W.simple
  tangent : W.form i X = 0
  incident : X ∈ closure (W.sector c)
  side : i ∈ c
  positive : 0 < W.form i L.split

namespace Branch
variable {X : R.cartanZeroLieAlgebra H'} (J : L.Branch B X)

def Reads (y : R.rhoCover H' P') (φ : R.zeroGroup → ℂ) (x : A.Q) (b : ℂ) : Prop :=
  SectorValue L.connected L.cartan' L.pos' y L.ν' φ LinearMap.id J.W J.c b
    ((charts J.d).extend x ∘ J.N)

set_option maxHeartbeats 1500000

theorem target {y : R.rhoCover H' P'} {φ : R.zeroGroup → ℂ} {x : A.Q} {b : ℂ}
    (hy : L.OnRay y X) (h : J.Reads y φ x b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H'),
      let p := L.z t * R.rhoCoverExp L.connected L.cartan' L.pos' z
      p ∈ R.rhoCoverRegularSet H' P' → 0 < J.W.form J.i z →
        R.invariantIntegral H' P' L.ν' φ p = b * (charts J.d).extend x (t • J.N X + J.N z) := by
  unfold Reads at h
  filter_upwards [hy, h.near (X := X) rfl J.simple J.tangent J.incident] with t ht hh
  rw [ht]
  filter_upwards [hh] with z hz
  dsimp only
  intro hp hpos
  simpa only [Function.comp_apply, LinearMap.id_apply, map_add, map_smul] using
    hz hp (ne_of_gt hpos) (iff_of_true hpos J.side)

/-- Shrinking the ray once works for every test function. -/
theorem small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖r • J.N X‖ ≤ 1 := by
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun r : ℝ => ‖r • J.N X‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h.smul (tendsto_const_nhds (x := J.N X))).norm
  filter_upwards [h0.eventually (gt_mem_nhds zero_lt_one)] with r hr
  exact le_of_lt hr

/-- The three fixed sector identities supply a comparison at every sufficiently
small positive scale. -/
def comparison (S : RootRay R H P) (hα : L.α = S.α) (hs : L.s = S.path)
    {y : R.rhoCover H' P'} (hy : L.OnRay y X) {φ : R.zeroGroup → ℂ}
    (hφ : R.schwartzSpace L.d φ) {x : A.Q} {b : ℂ} (hb : J.Reads y φ x b)
    {M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U} (hm : Function.Surjective M)
    {W : Walls U} {c d : Set W.I} {a : ℂ} (ha : a ≠ 0) {f g : U → ℂ}
    {v : U} (hX : M S.X = v) (hv : v ∈ W.simple) {i : W.I}
    (hi : ∀ z, W.form i (M z) = (S.α (R.cartanZeroToCartan H z)).im)
    (hc : v ∈ closure (W.sector c)) (hd : v ∈ closure (W.sector d))
    (hic : i ∈ c) (hid : i ∉ d)
    (hf : SectorValue S.connected S.cartan S.pos S.x L.ν φ M W c a f)
    (hg : SectorValue S.connected S.cartan S.pos S.x L.ν φ M W d a g)
    {r : ℝ} (hr : 0 < r) (hr' : ‖r • J.N X‖ ≤ 1) :
    (L.rescale hr).Comparison B x (r • v) f g where
  φ := φ
  schwartz := hφ
  y := y
  X := r • X
  ray := hy.rescale hr
  M := M
  onto := hm
  a := a
  nonzero := ha
  source := by
    filter_upwards [(dilation hr).eventually (S.source L hα hs hX hv hi hc hd hic hid hf hg)]
      with t ht
    simp only [smul_smul]
    exact ht
  d := J.d
  outside := J.outside
  N := J.N
  b := b
  coord := fun t => t • r • J.N X
  small := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [norm_smul, Real.norm_of_nonneg ht']
    exact mul_le_of_le_one_right ht' hr'
  side := J.W.form J.i
  positive := J.positive
  target := by
    filter_upwards [(dilation hr).eventually (J.target hy hb)] with t ht
    simp only [smul_smul]
    exact ht

end Branch
end Wall
end Cayley
end Langlands.Endoscopy.GeometricTransfer
