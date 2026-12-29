import Langlands.Endoscopy.SimultaneousTransfer.NormLift
import Langlands.Endoscopy.SimultaneousTransfer.NormFixedKernel

/-! # Norm coordinates with a common target conjugator on a slice -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open private NormChart.pull_regular from Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerMap
open private NormChart.sourceT_of_conj from Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
open private centralizer_iff_fixed NormChart.fixed_target_eq
  from Langlands.Endoscopy.SimultaneousTransfer.NormFamily
open private shift_diagram from Langlands.Endoscopy.SimultaneousTransfer.NormLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

namespace NormData
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormData α θ) (δ : rationalPoints H) (p : Regular α)
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

/-- A witness of the two matching equations with a regular rational source. -/
structure MatchCoordinates where
  t : rationalPoints N.chart.P.torus.toGrp
  x : rationalPoints (geometricGroup G)
  y : rationalPoints (geometricGroup H)
  source : (rationalTwist (geometricTwist α)).conj x (N.chart.sourceT t * N.chart.e) = up G p.val
  target : (rationalTwist (geometricTwist θ)).conj y
    (N.chart.targetT (N.chart.ξPoints t) * N.chart.e') = up H δ

namespace MatchCoordinates
variable {N δ p} {ε : rationalPoints H} {q : Regular α}
  (D : N.MatchCoordinates δ p) (B : N.MatchCoordinates ε q)

omit [IsAffineHom G.X.hom] in
private theorem fixed_up {a v : rationalPoints G} (ha : v ∈ (rationalTwist α).centralizer a) :
    up G v ∈ (rationalTwist (geometricTwist α)).centralizer (up G a) := by
  have ht := StableRepresentatives.conj_ext α v a
  rw [show (rationalTwist α).conj v a = a from ha, rationalExtend_eq_baseChangeBasePoint,
    rationalExtend_eq_baseChangeBasePoint] at ht
  exact ht.symm

variable [CharZero F]

theorem withTarget (he : ε * δ⁻¹ ∈ (rationalTwist θ).centralizer δ)
    (hq : N.Related ε q.val) : ∃ B : N.MatchCoordinates ε q, B.y = D.y := by
  obtain ⟨m⟩ := p.property
  obtain ⟨mp⟩ := m.geometric
  obtain ⟨mt⟩ := NormChart.pull_regular N.chart D.t _ _ mp D.source
  let v := ε * δ⁻¹
  have hv : D.y * up H v * D.y⁻¹ ∈ N.chart.targetT.range := by
    apply SubgroupFunctor.mem_range.mp
    rw [← NormChart.fixed_target_eq N.chart D.t N.weyl mt, ← centralizer_iff_fixed]
    change (rationalTwist (geometricTwist θ)).conj _ _ = _
    rw [TwistedSpace.conj_mul, TwistedSpace.conj_mul, D.target,
      show (rationalTwist (geometricTwist θ)).conj (up H v) (up H δ) = up H δ from fixed_up he,
      ← D.target, ← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one]
  obtain ⟨s, hs⟩ := hv
  obtain ⟨r, rfl⟩ := N.chart.onto s
  have hy := shift_diagram δ v _ _ _ _ D.target hs.symm
  rw [← map_mul, ← map_mul, show v * δ = ε from inv_mul_cancel_right _ _] at hy
  let w := N.chart.sourceT (r * D.t) * N.chart.e
  have hw : N.chart.Related (up H ε) w := ⟨r * D.t, 1, D.y, ParabolicChart.conj_one _ _, hy⟩
  obtain ⟨x, hx⟩ := normClass _ _ _ _ N.chart N.weyl _ _ _ hw hq
  exact ⟨⟨_, x, D.y, hx, hy⟩, rfl⟩

theorem centralizer {u : rationalPoints G} {v : rationalPoints H}
    (hu : u ∈ (rationalTwist α).centralizer p.val) (hv : N.CentralizerPair δ p.val u v) :
    ∃ s, D.x * up G u * D.x⁻¹ = N.chart.sourceT s ∧
      D.y * up H v * D.y⁻¹ = N.chart.targetT (N.chart.ξPoints s) ∧
      rationalPoints.map (CommGroupScheme.groupHom N.chart.a.torusIso.hom) s = s := by
  obtain ⟨m⟩ := p.property
  obtain ⟨mp⟩ := m.geometric
  obtain ⟨mt⟩ := NormChart.pull_regular N.chart D.t _ _ mp D.source
  have hc : (rationalTwist (geometricTwist α)).conj (D.x * up G u * D.x⁻¹)
      (N.chart.sourceT D.t * N.chart.e) = N.chart.sourceT D.t * N.chart.e := by
    rw [TwistedSpace.conj_mul, TwistedSpace.conj_mul, D.source,
      show (rationalTwist (geometricTwist α)).conj (up G u) (up G p.val) = up G p.val from fixed_up hu,
      ← D.source, ← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one]
  obtain ⟨s, hs⟩ := NormChart.sourceT_of_conj N.chart D.t mt _ hc
  let d := D.y⁻¹ * N.chart.targetT (N.chart.ξPoints s) * D.y
  have hd : D.y * d * D.y⁻¹ = N.chart.targetT (N.chart.ξPoints s) := by unfold d; group
  have e : up H v = d := NormChart.CentralizerPair.unique N.weyl mp hv
    ⟨_, _, _, D.source, D.target, s, hs.symm, hd⟩
  exact ⟨s, hs.symm, by rw [e, hd],
    N.chart.fixed_coordinate _ _ _ _ _ D.source (fixed_up hu) hs.symm⟩

theorem difference (hy : D.y = B.y) {u w : rationalPoints G} {v : rationalPoints H}
    (hu : u ∈ (rationalTwist α).centralizer p.val) (hw : w ∈ (rationalTwist α).centralizer q.val)
    (hv : N.CentralizerPair δ p.val u v) (hv' : N.CentralizerPair ε q.val w v) :
    (D.x * up G u * D.x⁻¹) * (B.x * up G w * B.x⁻¹)⁻¹ ∈ N.chart.fixedKernel := by
  obtain ⟨s, hs, he, h⟩ := D.centralizer hu hv
  obtain ⟨r, hr, he', h'⟩ := B.centralizer hw hv'
  rw [hy] at he
  have : Mono N.chart.Q.inclusion.hom.hom := N.chart.Q.isMaximalTorus.2.1.mono_overHom
  rw [hs, hr]
  exact N.chart.mul_inv_mem_fixedKernel h h' ((cancel_mono N.chart.Q.inclusion.hom.hom).mp
    (he.symm.trans he'))

end MatchCoordinates
end NormData
end Langlands.Endoscopy.SimultaneousTransfer
