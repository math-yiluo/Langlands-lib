import Langlands.Endoscopy.SimultaneousTransfer.CompactSpectrum
import Langlands.Endoscopy.SimultaneousTransfer.StableCompact
import Langlands.Endoscopy.SimultaneousTransfer.NormFixedKernel
import Langlands.Endoscopy.SimultaneousTransfer.TwistedCompact

/-! # Compact bounds on torus coordinates up to conjugacy -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
open private RegularSlice.diagonal_embedding from Langlands.Endoscopy.SimultaneousTransfer.StableCompact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace CompactSpectrum
variable {K : Type u} [NormedField K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  (hT : IsTorus T.toGrp) (j : T.toGrp ⟶ G)

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X

include hT in
/-- Bound the torus image when some conjugate of the given power is bounded. -/
theorem torus_power {S : Set (rationalPoints G)} (hs : IsCompact S) {k : ℕ} (hk : 0 < k) :
    ∃ L : Set (rationalPoints G), IsCompact L ∧ ∀ y ∈ (rationalPoints.map j).range,
      ∀ g : rationalPoints G, g⁻¹ * y ^ k * g ∈ S → y ∈ L := by
  obtain ⟨n, R, hR, hd⟩ := RegularSlice.diagonal_embedding hT j
  obtain ⟨L, hL, h⟩ := diagonal_power (hs.image hR.continuous) hk
  refine ⟨_, hR.isCompact_preimage hL, ?_⟩
  rintro _ ⟨z, rfl⟩ g hg
  apply h _ (hd z) _ (R g)
  · exact ⟨_, hg, by rw [map_mul, map_mul, map_inv, map_pow]⟩
  · simpa only [map_inv] using hd z⁻¹

variable [IsAffine T.toGrp.X.left]
local instance : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology K T.toGrp.X

include hT in
/-- For a closed inclusion, the parameters themselves lie in a compact set. -/
theorem torus_parameters [IsClosedImmersion j.hom.hom.left]
    {S : Set (rationalPoints G)} (hs : IsCompact S) :
    ∃ L : Set (rationalPoints T.toGrp), IsCompact L ∧ ∀ z, ∀ g : rationalPoints G,
      g⁻¹ * rationalPoints.map j z * g ∈ S → z ∈ L := by
  obtain ⟨L, hL, h⟩ := torus_power hT j hs (Nat.zero_lt_one)
  have he : IsClosedEmbedding (rationalPoints.map j) :=
    isClosedEmbedding_rationalPointMap K j.hom.hom
  refine ⟨_, he.isCompact_preimage hL, fun z g hg => h _ ⟨z, rfl⟩ g ?_⟩
  rwa [pow_one]

end CompactSpectrum

namespace NormChart
open private Langlands.Stabilization.Descent.NormParameters.torus_power
  Langlands.Stabilization.Descent.NormParameters.product
  Langlands.Stabilization.Descent.NormParameters.ξ_product
  Langlands.Stabilization.Descent.NormParameters.restrict_β
  from Langlands.Stabilization.Descent.NormParametersProof
open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass

variable {K : Type u} [NormedField K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ)

private abbrev sourceAction := rationalPoints.map (adjointAt α N.e).hom

/-- Product in the chart at the source origin with final torus correction `u`.
When the action to power `k` is conjugation by the image of `u`, the product
changes by ordinary conjugation under twisted conjugation of the argument. -/
def sourcePower (k : ℕ) (u : rationalPoints N.P.torus.toGrp) (p : rationalPoints G) :
    rationalPoints G :=
  RegularSlice.iterateProduct N.sourceAction (p * N.e⁻¹) k * N.sourceT u

private theorem iterateProduct_conj (t : rationalPoints N.P.torus.toGrp) (g : rationalPoints G)
    (n : ℕ) : RegularSlice.iterateProduct N.sourceAction (g⁻¹ * N.sourceT t * N.sourceAction g) n =
      g⁻¹ * N.sourceT (Langlands.Stabilization.Descent.NormParameters.product N t n) *
        (N.sourceAction)^[n] g := by
  induction n with
  | zero => simp [RegularSlice.iterateProduct, Langlands.Stabilization.Descent.NormParameters.product]
  | succ n ih =>
    rw [RegularSlice.iterateProduct, ih, Langlands.Stabilization.Descent.NormParameters.product,
      map_mul, map_mul, map_inv, Langlands.Stabilization.Descent.NormParameters.restrict_β, map_mul,
      Function.iterate_succ_apply']
    group

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X

theorem continuous_sourcePower (k : ℕ) (u : rationalPoints N.P.torus.toGrp) :
    Continuous (N.sourcePower k u) := by
  have := rationalPoint_isTopologicalGroup K G
  have hb : Continuous N.sourceAction := continuous_rationalPointMap K (adjointAt α N.e).hom.hom.hom
  exact ((RegularSlice.continuous_iterateProduct N.sourceAction hb k).comp
    (continuous_id.mul continuous_const)).mul continuous_const

variable [IsAlgClosed K] [IsAffine H.X.left]
local instance : TopologicalSpace (rationalPoints H) := rationalPointTopology K H.X

/-- A single positive power of the untwisted target coordinate has representatives
in a compact set for all pairs whose source lies in the specified compact set. -/
theorem compact_power (hα : ∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints G,
    (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso r)
    {S : Set (rationalPoints G)} (hs : IsCompact S) :
    ∃ k : ℕ, 0 < k ∧ ∃ L : Set (rationalPoints H), IsCompact L ∧
      ∀ p ∈ S, ∀ x, N.Related x p → ∃ g : rationalPoints H, g⁻¹ * (x * N.e'⁻¹) ^ k * g ∈ L := by
  have := rationalPoint_isTopologicalGroup K G
  obtain ⟨k, hk, u, hu⟩ :=
    Langlands.Stabilization.Descent.NormParameters.torus_power N hα
  have : IsAffine N.P.torus.toGrp.X.left :=
    SplittingAssembly.isAffine_of_isTorus _ N.P.isMaximalTorus.1
  have : IsClosedImmersion N.P.inclusion.hom.hom.left := N.P.isMaximalTorus.2.1
  let : TopologicalSpace (rationalPoints N.P.torus.toGrp) := rationalPointTopology K N.P.torus.toGrp.X
  have := rationalPoint_isTopologicalGroup K N.P.torus.toGrp
  obtain ⟨U, hU, bound⟩ := CompactSpectrum.torus_parameters N.P.isMaximalTorus.1
    N.P.inclusion (hs.image (N.continuous_sourcePower k u))
  let φ := N.targetT.comp N.ξPoints
  have hφ : Continuous φ := continuous_rationalPointMap K
    ((CommGroupScheme.groupHom N.ξ).hom.hom ≫ N.Q.inclusion.hom.hom)
  refine ⟨k, hk, _, hU.image (hφ.comp (continuous_id.mul (continuous_const (y := u⁻¹)))), ?_⟩
  rintro p hp x ⟨t, g, y, hg, hy⟩
  have ht : Langlands.Stabilization.Descent.NormParameters.product N t k * u ∈ U := by
    refine bound _ g ⟨p, hp, ?_⟩
    unfold sourcePower
    rw [← hg, conj_at_origin, mul_inv_cancel_right, iterateProduct_conj, hu, map_mul]
    group
  refine ⟨y⁻¹, _, ht, ?_⟩
  change N.targetT (N.ξPoints
    (Langlands.Stabilization.Descent.NormParameters.product N t k * u * u⁻¹)) = _
  rw [mul_inv_cancel_right, Langlands.Stabilization.Descent.NormParameters.ξ_product,
    map_pow, ← hy, conj_at_origin, N.central,
    Iso.refl_hom, rationalPoints.map_apply (𝟙 H), Grp.id_hom_hom, Category.comp_id,
    mul_inv_cancel_right, inv_inv]
  rw [← conj_pow]
  group

end NormChart
end Langlands.Endoscopy.SimultaneousTransfer
