import Langlands.Endoscopy.SimultaneousTransfer.NormFixedKernel
import Langlands.Endoscopy.SimultaneousTransfer.NormFixed
import Langlands.Endoscopy.SimultaneousTransfer.CentralBump

/-! # Normalized torus parameters on a regular source slice -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme FiniteOrderStableTorusReduction Langlands.Stabilization.Descent
open Langlands.AlgebraicGeometry.PointTopology
open private normalizer_conjugator normalizer_range conj_fixing_origin
  from Langlands.Endoscopy.SimultaneousTransfer.NormClass
open private NormChart.sourceT_of_conj from Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
open private NormChart.pull_regular from Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerMap
open private centralizer_iff_fixed from Langlands.Endoscopy.SimultaneousTransfer.NormFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

namespace NormChart
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormChart α θ) {p u : rationalPoints G}

/-- Geometric norm parameters embedded in the pinned target torus, with the
central twisted origin removed. -/
def pinnedNorm (p : rationalPoints G) : Set (rationalPoints H) :=
  N.targetT '' normParameters N p

theorem mem_pinnedNorm {b : rationalPoints H} : b ∈ N.pinnedNorm p ↔
    ∃ t x, (rationalTwist α).conj x (N.sourceT t * N.e) = p ∧
      N.targetT (N.ξPoints t) = b := by
  constructor
  · rintro ⟨_, ⟨t, x, rfl, he⟩, rfl⟩
    exact ⟨t, x, he, rfl⟩
  · rintro ⟨t, x, he, rfl⟩
    exact ⟨_, ⟨t, x, rfl, he⟩, rfl⟩

theorem pinnedNorm_conj (g : rationalPoints G) (p : rationalPoints G) :
    N.pinnedNorm ((rationalTwist α).conj g p) = N.pinnedNorm p := by
  ext b
  rw [N.mem_pinnedNorm, N.mem_pinnedNorm]
  constructor
  · rintro ⟨t, x, hx, rfl⟩
    exact ⟨t, x * g⁻¹, by rw [TwistedSpace.conj_mul, hx, ← TwistedSpace.conj_mul,
      mul_inv_cancel, ParabolicChart.conj_one], rfl⟩
  · rintro ⟨t, x, hx, rfl⟩
    exact ⟨t, x * g, by rw [TwistedSpace.conj_mul, hx], rfl⟩

private theorem coordinate (m : RegularModel α p) (hu : u ∈ (rationalTwist α).centralizer p)
    {t : rationalPoints N.P.torus.toGrp} {x : rationalPoints G}
    (hx : (rationalTwist α).conj x (N.sourceT t * N.e) = p) :
    ∃ s, x * u * x⁻¹ = N.sourceT s := by
  obtain ⟨mt⟩ := NormChart.pull_regular N t p x m hx
  obtain ⟨s, hs⟩ := NormChart.sourceT_of_conj N t mt (x * u * x⁻¹) (by
    rw [TwistedSpace.conj_mul, TwistedSpace.conj_mul, hx,
      show (rationalTwist α).conj u p = p from hu,
      ← hx, ← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one])
  exact ⟨s, hs.symm⟩

private theorem shift {t s : rationalPoints N.P.torus.toGrp} {x : rationalPoints G}
    (hx : (rationalTwist α).conj x (N.sourceT t * N.e) = p) (hs : x * u * x⁻¹ = N.sourceT s) :
    (rationalTwist α).conj x (N.sourceT (s * t) * N.e) = u * p := by
  rw [map_mul, ← hs, ← hx]
  change x⁻¹ * _ * _ = u * (x⁻¹ * _ * _)
  group

variable [CharZero K] [IsAlgClosed K]

theorem pinnedNorm_finite (hα : ∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints G,
    (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso r) (p : rationalPoints G) :
    (N.pinnedNorm p).Finite :=
  (normParametersFinite K G H α θ N hα p).image _

/-- Conjugating a parameter back into the pinned target torus preserves membership. -/
theorem conjugate_pinnedNorm (weyl : N.WeylCompatibility) {b : rationalPoints H}
    (hb : b ∈ N.pinnedNorm p) (g : rationalPoints H)
    (hg : g * b * g⁻¹ ∈ N.targetT.range) : g * b * g⁻¹ ∈ N.pinnedNorm p := by
  obtain ⟨t, x, hx, rfl⟩ := N.mem_pinnedNorm.mp hb
  obtain ⟨s, hs⟩ := hg
  have : Smooth H.X.hom := N.Q.isConnectedReductive.smooth
  obtain ⟨n, hn, he⟩ := normalizer_conjugator N.Q.isMaximalTorus (N.ξPoints t) s g hs.symm
  obtain ⟨z, hz, lift⟩ := weyl n⁻¹
    (fun t => by rw [inv_inv]; exact normalizer_range hn t)
    (normalizer_range ((normalizerPoints _).inv_mem hn))
  obtain ⟨r, hr, hr'⟩ := lift t
  rw [inv_inv] at hr'
  refine N.mem_pinnedNorm.mpr ⟨r, z⁻¹ * x, ?_, hr'.symm.trans (he.trans hs)⟩
  have h : (rationalTwist α).conj z (N.sourceT t * N.e) = N.sourceT r * N.e := by
    rw [conj_fixing_origin α hz, hr]
  rw [← h, ← TwistedSpace.conj_mul, mul_inv_cancel_left, hx]

omit [CharZero K] [IsAlgClosed K] in
private theorem retract_parameter (m : RegularModel α (u * p))
    (hu : u ∈ (rationalTwist α).centralizer p)
    (he : (rationalTwist α).centralizer (u * p) = (rationalTwist α).centralizer p)
    {d : rationalPoints H} (hd : d ∈ N.pinnedNorm (u * p)) :
    ∃ b ∈ N.pinnedNorm p, ∃ v, N.CentralizerPair (b * N.e') p u v ∧ v * b = d := by
  obtain ⟨t, x, hx, rfl⟩ := N.mem_pinnedNorm.mp hd
  obtain ⟨s, hs⟩ := N.coordinate m (show u ∈ (rationalTwist α).centralizer (u * p) by rwa [he]) hx
  have h : (rationalTwist α).conj x (N.sourceT (s⁻¹ * t) * N.e) = p := by
    rw [N.shift (u := u⁻¹) hx (by rw [map_inv, ← hs]; group), inv_mul_cancel_left]
  refine ⟨_, N.mem_pinnedNorm.mpr ⟨_, _, h, rfl⟩, N.targetT (N.ξPoints s), ?_, ?_⟩
  · exact ⟨_, _, 1, h, ParabolicChart.conj_one _ _, s, hs, by simp⟩
  · simp only [map_mul, map_inv, mul_inv_cancel_left]

private theorem strong_shift (m : RegularModel α p)
    (he : (rationalTwist α).centralizer (u * p) = (rationalTwist α).centralizer p)
    {t s : rationalPoints N.P.torus.toGrp} {x : rationalPoints G}
    (hx : (rationalTwist α).conj x (N.sourceT t * N.e) = p) (hs : x * u * x⁻¹ = N.sourceT s) :
    N.Strong (N.targetT (N.ξPoints s) * N.targetT (N.ξPoints t) * N.e') := by
  rw [← map_mul, ← map_mul]
  refine ⟨_, ⟨s * t, 1, 1, ParabolicChart.conj_one _ _, ParabolicChart.conj_one _ _⟩,
    N.regular_of_fixed _ ?_⟩
  intro g hg
  have hf : g ∈ (rationalTwist α).centralizer (N.sourceT (s * t) * N.e) := by
    rw [centralizer_iff_fixed, mem_endomorphismFixedSubgroup]
    exact hg
  have hq := N.shift hx hs
  have hi : x⁻¹ * g * x ∈ (rationalTwist α).centralizer p := by
    rw [← he, ← hq]
    change (rationalTwist α).conj _ _ = _
    rw [← TwistedSpace.conj_mul, mul_assoc x⁻¹, mul_inv_cancel_left, TwistedSpace.conj_mul,
      show (rationalTwist α).conj g (N.sourceT (s * t) * N.e) = N.sourceT (s * t) * N.e from hf]
  obtain ⟨w, hw⟩ := N.coordinate m hi hx
  exact ⟨w, by rw [← hw]; group⟩

variable [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
local instance pinnedSourceTopology : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology K G.X
local instance pinnedTargetTopology : TopologicalSpace (rationalPoints H) :=
  rationalPointTopology K H.X

private theorem compact_shift (weyl : N.WeylCompatibility) (m : RegularModel α p)
    {U : Set (rationalPoints G)} (hc : IsCompact U)
    (hu : U ⊆ (rationalTwist α).centralizer p)
    (he : ∀ u ∈ U, (rationalTwist α).centralizer (u * p) = (rationalTwist α).centralizer p)
    (b : N.pinnedNorm p) :
    ∃ C : Set (rationalPoints H), IsCompact C ∧ (∀ d ∈ C, N.Strong (d * N.e')) ∧
      ∀ u ∈ U, ∀ v, N.CentralizerPair (b.val * N.e') p u v → v * b.val ∈ C := by
  have := rationalPoint_isTopologicalGroup K G
  have := rationalPoint_isTopologicalGroup K H
  have : IsAffine N.P.torus.toGrp.X.left := isAffine_of_isAffineHom N.P.torus.toGrp.X.hom
  have : IsClosedImmersion N.P.inclusion.hom.hom.left := N.P.isMaximalTorus.2.1
  let : TopologicalSpace (rationalPoints N.P.torus.toGrp) := rationalPointTopology K N.P.torus.toGrp.X
  have hj : IsClosedEmbedding N.sourceT := isClosedEmbedding_rationalPointMap K N.P.inclusion.hom.hom
  have hφ : Continuous (N.targetT.comp N.ξPoints) := continuous_rationalPointMap K
    ((CommGroupScheme.groupHom N.ξ).hom.hom ≫ N.Q.inclusion.hom.hom)
  obtain ⟨t, x, hx, ht⟩ := N.mem_pinnedNorm.mp b.property
  have hu' : IsCompact ((fun a => x * a * x⁻¹) '' U) :=
    hc.image ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨_, (hj.isCompact_preimage hu').image (hφ.mul (continuous_const (y := b.val))), ?_, ?_⟩
  · rintro _ ⟨s, ⟨u, h, hs⟩, rfl⟩
    change N.Strong (N.targetT (N.ξPoints s) * b.val * N.e')
    rw [← ht]
    exact N.strong_shift m (he u h) hx hs
  · intro u h v hv
    obtain ⟨s, hs⟩ := N.coordinate m (hu h) hx
    have hv' : v = N.targetT (N.ξPoints s) :=
      CentralizerPair.unique weyl m hv
        ⟨_, _, 1, hx, by rw [ParabolicChart.conj_one, ht], s, hs, by simp⟩
    exact ⟨s, ⟨u, h, hs⟩, congrArg (· * b.val) hv'.symm⟩

/-- Over a compact part of the full centralizer preserving the stabilizer, the
normalized parameters of regular translates stay in a compact set of strong norms. -/
theorem compact_pinnedNorm (weyl : N.WeylCompatibility) (m : RegularModel α p)
    (hf : (N.pinnedNorm p).Finite) {U : Set (rationalPoints G)} (hc : IsCompact U)
    (hu : U ⊆ (rationalTwist α).centralizer p)
    (he : ∀ u ∈ U, (rationalTwist α).centralizer (u * p) = (rationalTwist α).centralizer p) :
    ∃ C : Set (rationalPoints H), IsCompact C ∧ (∀ d ∈ C, N.Strong (d * N.e')) ∧
      ∀ u ∈ U, RegularModel α (u * p) → N.pinnedNorm (u * p) ⊆ C := by
  let : Finite (N.pinnedNorm p) := hf
  choose C hC hS hB using N.compact_shift weyl m hc hu he
  refine ⟨_, isCompact_iUnion hC, ?_, ?_⟩
  · intro d hd
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hd
    exact hS b d hb
  · intro u h mq d hd
    obtain ⟨b, hb, v, hv, rfl⟩ := N.retract_parameter mq (hu h) (he u h) hd
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hB ⟨b, hb⟩ u h v hv⟩

end NormChart
end Langlands.Endoscopy.SimultaneousTransfer
