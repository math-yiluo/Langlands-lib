import Langlands.Stabilization.Local.TwistedMeasuredDefect
import Langlands.Stabilization.Local.TwistedMeasuredDescentProof
import Langlands.Stabilization.Local.TwistedInvariantProof
import Langlands.Stabilization.Local.TwistedPatchingProof
import Langlands.Stabilization.Local.TwistedDimensionProof
import Langlands.Stabilization.Local.TwistedSupportProof
import Langlands.Stabilization.Local.TwistedDetectionProof
import Langlands.Stabilization.Local.TwistedEquisingularProof
import Langlands.Stabilization.Local.TwistedGermProof
import Langlands.Stabilization.Local.EpsilonPatchProof
import Langlands.Stabilization.Local.EpsilonEvaluationProof

/-! # The measured compact difference and the germ construction -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
  {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
  {A : StableCoordinates M}

private theorem measured_split (R : MeasuredPair.{v,w} C A P O) (p : L.L.regular)
    (hp : M.tests.eval p.val ∈ sourceGeom M) (f : X.tests.Q) :
    regularRow C f p = R.correction p hp f +
      (sourceChart M).almost.eval p.val (R.difference f) := by
  obtain ⟨I, hi, _, _, _, link⟩ := twistedInvariant P R.presentation O
  let d : sourceGeom M := ⟨M.tests.eval p.val, hp⟩
  have top : R.link.compact d.val f - ∑ l, I l d (R.link.θ l f) = regularRow C f p := by
    rw [R.link.compact_apply, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem ⊤ (Finset.mem_univ _)]
    · rw [R.diagonal, R.atTop I hi p hp, R.atTopE]
      rfl
    · intro l _ hl
      rw [R.proper I hi l hl p hp, sub_self]
  have bot : P.compact S ⊤ d (R.top f) - ∑ l, I l d (R.link.θ l f) =
      (sourceChart M).almost.eval p.val (R.difference f) := by
    rw [link, Finset.filter_true_of_mem (fun _ _ => le_top),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem ⊥ (Finset.mem_univ _)]
    · rw [← map_sub, ← R.atBottom I hi p hp]
      change I ⊥ d _ = I ⊥ d (R.bottom (R.bottom.symm _))
      rw [R.bottom.apply_symm_apply]
      rfl
    · intro l _ hl
      rw [R.above l hl, sub_self]
  rw [← top, ← bot]
  change _ = R.link.compact d.val f - P.compact S ⊤ d (R.top f) + _
  rw [sub_add_sub_cancel]

omit [CharZero F] in
private theorem regular_carried (p : Regular M.α) (hp : M.tests.eval p ∈ sourceGeom M) :
    Carried (M := M) ⟨M.tests.eval p, hp⟩ (pointOrbit M p.val) := by
  refine ⟨⟨{p.val}, Set.finite_singleton _, ?_⟩, ?_⟩
  · rintro x ⟨a, rfl⟩
    exact ⟨p.val, rfl, a, Subgroup.mem_top _, rfl⟩
  intro f hf
  let B := rationalTwist M.α
  let g : SchwartzBruhat (rationalPoints M.G) := f
  have hz : weightedOrbit B p.val (M.D.le p) M.D.ω g = 0 := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        have ha : g (B.conj a p.val) = 0 := hf _ ⟨a, rfl⟩
        rw [descend_mk]
        exact mul_eq_zero_of_right _ ha
    · rfl
  change sqrtDiscriminant M.α p.val * ∫ q, weightedOrbit B p.val (M.D.le p) M.D.ω g q
    ∂(M.D.neutral p).ν = 0
  simp [hz]

private theorem measured_bound (R : MeasuredPair.{v,w} C A P O) (f : X.tests.Q) :
    ∃ K : Set A.param.T, IsCompact K ∧ ∀ p : L.L.regular, A.coord.index p.val ∉ K →
      ∀ hp, R.correction p hp f = 0 := by
  obtain ⟨_, _, _, _, _, _, bound⟩ := twistedMeasuredDescent A.param.P R.matching R.link
  obtain ⟨K, hK, _, hK'⟩ := bound f
  obtain ⟨Ω, hΩ, hv⟩ := ((twistedGeometric P).2 R.presentation S H).2.2.2.2.1 ⊤ (R.top f)
  refine ⟨K ∪ A.param.P.value '' Ω, hK.union (hΩ.image A.param.P.continuous), ?_⟩
  intro p hn hp
  change R.link.compact (M.tests.eval p.val) f -
    P.compact S ⊤ ⟨M.tests.eval p.val, hp⟩ (R.top f) = 0
  rw [hK' p (R.regular p) (fun h => hn (Or.inl h)), sub_eq_zero]
  symm
  apply hv _ _ (regular_carried p.val hp)
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨a, ha⟩ ⟨x, y, hy, he⟩
  apply hn
  refine Or.inr ⟨y, hy, ?_⟩
  exact ((A.param.P.invariant (MulOpposite.unop x) y).symm.trans
    (congrArg A.param.P.value (he.symm.trans ha.symm))).trans (A.param.P.invariant a _)

set_option maxHeartbeats 1800000 in
theorem twistedMeasuredDefect : TwistedMeasuredDefectStatement.{v,w} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R
  obtain ⟨le, reg⟩ := (sourceStabilityLaws M X).1 L
  refine ⟨fun p => ⟨le (reg p), measured_split R p _⟩, measured_bound R, ?_⟩
  intro B I J hi hj exp
  have away : Epsilon.Away (chart M) X.tests A.coord.index B.coord.index
      (exceptional t B.param.P.value) L.L.regular C.invariant.integral
      (C.E.integral C.stable) R.difference := by
    intro f _
    obtain ⟨K, hk, hv⟩ := measured_bound R f
    refine ⟨K, hk, fun i h hn => ?_⟩
    let p : L.L.regular := ⟨i, h⟩
    change regularRow C f p = _
    rw [measured_split R p (le (reg p)), hv p hn, zero_add]
  obtain ⟨_, rep, _, geom⟩ := twistedPatching twistedDimension twistedSupport
    twistedDetection twistedEquisingular twistedGerm (Epsilon.detection orbitalQuotient)
    Epsilon.evaluation C I J hi hj A B (exp twistedDimension) R.difference away
  obtain ⟨c, hc⟩ := rep.2.2.2.1
  refine ⟨rep, ⟨c, fun f => ⟨hc f, ?_⟩⟩, geom⟩
  intro p hp
  have he : (sourceChart M).almost.eval p.val (epsilon C B.coord f) = regularRow C f.val p :=
    rep.1 f p.val p.property
  have hc' : epsilon C B.coord f = R.difference f.val + (sourceChart M).ofCompact (c f) := hc f
  rw [hc', map_add, measured_split R p hp, add_comm] at he
  have hv : (sourceChart M).almost.eval p.val ((sourceChart M).ofCompact (c f)) =
      M.tests.eval p.val (c f) := by
    obtain ⟨⟨Z, hz⟩, laws⟩ := Epsilon.evaluation (chart M) A.coord.index A.coord.param
    have hs := hp
    rw [(twistedSupport (Epsilon.exceptional ordinaryShalikaLaws) A.coord).1] at hs
    exact (DFunLike.congr_fun ((laws Z hz).1 p.val).symm ((chart M).orb.ofCompact
      (c f))).trans (((laws Z hz).2 _ hs).2.2 (c f))
  exact hv.symm.trans (add_right_cancel he)

end Langlands.Stabilization.Local.Twisted
