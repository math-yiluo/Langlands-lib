import Langlands.Stabilization.Local.TwistedCompactDefect
import Langlands.Stabilization.Local.TwistedProjectedProof
import Langlands.Stabilization.Local.TwistedParametersProof
import Langlands.Stabilization.Local.TwistedLiftProof
import Langlands.Stabilization.Local.TwistedLinksProof
import Langlands.Stabilization.Local.TwistedPatchingProof
import Langlands.Stabilization.Local.TwistedDimensionProof
import Langlands.Stabilization.Local.TwistedSupportProof
import Langlands.Stabilization.Local.TwistedDetectionProof
import Langlands.Stabilization.Local.TwistedEquisingularProof
import Langlands.Stabilization.Local.TwistedGermProof
import Langlands.Stabilization.Local.EpsilonPatchProof
import Langlands.Stabilization.Local.EpsilonEvaluationProof
import Langlands.Stabilization.Local.EndoscopicLinkProof
import Langlands.Stabilization.Local.WeightedDifferenceProof
import Langlands.Stabilization.Local.CompactClassProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof

/-! # From bounds at regular points to a compact test on the Levi -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open HarmonicAnalysis Classical
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {S : LinkData C (fun g => chart (G g))}
  {A : StableCoordinates M}

private theorem ordinary_bound (R : CompactModels.{w} S A) (f : X.tests.Q) :
    ∃ K : Set A.param.T, IsCompact K ∧
      ∀ p : L.L.regular, A.coord.index p.val ∉ K → S.cI p ⊤ (S.top f) = 0 := by
  obtain ⟨Ω, hΩ, hv⟩ := (twistedReduction.2 L).2.2 G R.levi R.regular R.geometry
    R.equi S.sys S.cI (fun p g u => (S.recursion p g u).trans
      (congrArg (· - _) (R.integral p g u))) ⊤ (S.top f)
  refine ⟨A.param.P.value '' Ω, hΩ.image A.param.P.continuous, fun p hp => hv p ?_⟩
  apply Set.disjoint_singleton_left.mpr
  rintro ⟨x, y, hy, he⟩
  apply hp
  refine ⟨y, hy, ?_⟩
  change A.param.P.value y = A.param.P.value p.val.val
  rw [he]
  exact (A.param.P.invariant (MulOpposite.unop x) y).symm

set_option maxHeartbeats 800000 in
private theorem ambient_bound (R : CompactModels.{w} S A) (P : LeviParameters C.E A.param.P)
    (f : X.tests.Q) (i : C.E.Idx) :
    ∃ K : Set A.param.T, IsCompact K ∧
      ∀ y ∉ K, ∀ d : stableGeom (C.E.levi i).Y,
        StableSupport (C.E.levi i).Y d ((P.target i).value ⁻¹' {y}) →
        S.individual i d.val f = 0 := by
  let U := C.E.ambient i
  have hv := twistedProjected.{w}.2 U (R.rows i) (R.projected i)
  choose Ω hΩ h using fun j => hv j ((U.E.entry j).transfer f)
  refine ⟨(P.target i).value '' (⋃ j, Ω j), (isCompact_iUnion hΩ).image
    (P.target i).continuous, fun y hy d hd => ?_⟩
  rw [R.individual i _ d.property]
  unfold AmbientTransfers.individual endoscopicWeighted
  erw [LinearMap.sum_apply, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  apply smul_eq_zero_of_right
  have he : (R.rows i j).exists_extend.choose d.val = R.rows i j d :=
    LinearMap.congr_fun (R.rows i j).exists_extend.choose_spec d
  refine (DFunLike.congr_fun he ((U.E.entry j).transfer f)).trans (h j d _ hd ?_)
  apply Set.disjoint_left.mpr
  rintro z hz ⟨x, a, ha, rfl⟩
  exact hy ⟨a, Set.mem_iUnion.mpr ⟨j, ha⟩, (P.invariant i (MulOpposite.unop x) a).symm.trans hz⟩

private theorem transfer_bound (R : CompactModels.{w} S A) (f : X.tests.Q) :
    ∃ K : Set A.param.T, IsCompact K ∧
      ∀ p : L.L.regular, A.coord.index p.val ∉ K → S.cIE (M.tests.eval p.val) f = 0 := by
  obtain ⟨P, _⟩ := (twistedParameters C.E A.param.P R.target R.matching).1
  choose K hK hv using ambient_bound R P f
  refine ⟨⋃ i, K i, isCompact_iUnion hK, fun p hp => ?_⟩
  obtain ⟨d, hd, hs⟩ := (twistedLift C.E A.param.P P).2 p
  rw [← hd]
  refine (S.computes d f).trans ?_
  exact Finset.sum_eq_zero fun i _ => hv i _ (fun h => hp (Set.mem_iUnion.mpr ⟨i, h⟩))
    (d i) (hs i)

set_option maxHeartbeats 1600000 in
theorem twistedCompactDefect : TwistedCompactDefectStatement.{w} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G S A B R
  have both (f : X.tests.Q) : ∃ K : Set A.param.T, IsCompact K ∧
      ∀ p : L.L.regular, A.coord.index p.val ∉ K →
        S.cI p ⊤ (S.top f) = 0 ∧ S.cIE (M.tests.eval p.val) f = 0 := by
    obtain ⟨K, hK, ho⟩ := ordinary_bound R f
    obtain ⟨U, hU, he⟩ := transfer_bound R f
    exact ⟨K ∪ U, hK.union hU, fun p hp =>
      ⟨ho p (fun h => hp (Or.inl h)), he p (fun h => hp (Or.inr h))⟩⟩
  refine ⟨both, ?_⟩
  intro I J hi hj exp θ
  have away : Epsilon.Away (chart M) X.tests A.coord.index B.coord.index
      (exceptional t B.param.P.value) L.L.regular C.invariant.integral
      (C.E.integral C.stable) θ := by
    intro f _
    obtain ⟨K, hK, h⟩ := both f
    refine ⟨K, hK, fun i hi hn => ?_⟩
    let p : L.L.regular := ⟨i, hi⟩
    obtain ⟨h₁, h₂⟩ := h p hn
    change regularRow C f p = _
    rw [twistedLinks sourceStabilityLaws CompactSystem.link LinkExpansion.endoscopicLink
      LinkPair.weightedDifference OrbitalChart.compactClass S p f, h₁, h₂, sub_zero, zero_add]
  obtain ⟨_, rep, _, geom⟩ := twistedPatching twistedDimension twistedSupport
    twistedDetection twistedEquisingular twistedGerm (Epsilon.detection orbitalQuotient)
    Epsilon.evaluation C I J hi hj A B (exp twistedDimension) θ away
  obtain ⟨c, hc⟩ := rep.2.2.2.1
  obtain ⟨s, hs⟩ := M.tests.classOf.exists_rightInverse_of_surjective M.tests.kernel.range_mkQ
  let u := s.comp c
  refine ⟨u, fun f => ?_⟩
  have he : epsilon C B.coord f = θ f.val + (sourceChart M).ofCompact
      (M.tests.classOf (u f)) := by
    have heq : M.tests.classOf (u f) = c f := DFunLike.congr_fun hs (c f)
    rw [heq]
    exact hc f
  have value (δ : Dist M.tests) (hδ : δ ∈ sourceGeom M) :
      C.E.integral C.stable δ f.val - C.invariant.integral δ f.val =
        (∑ᶠ a, δ.comp ((sourceChart M).component a)) (θ f.val) + δ (M.tests.classOf (u f)) := by
    rw [← (geom δ hδ).2 f, he, map_add]
    rw [(twistedSupport (Epsilon.exceptional ordinaryShalikaLaws) A.coord).1] at hδ
    obtain ⟨⟨D, hd⟩, laws⟩ := Epsilon.evaluation (chart M) A.coord.index A.coord.param
    obtain ⟨_, hsum, hcomp⟩ := (laws D hd).2 δ hδ
    exact congrArg (_ + ·) ((congrArg (fun v => v ((sourceChart M).ofCompact
      (M.tests.classOf (u f)))) hsum.symm).trans (hcomp _))
  refine ⟨he, fun δ hδ => ⟨(geom δ hδ).1, value δ hδ⟩, ?_⟩
  let v : SchwartzBruhat (rationalPoints M.G) := u f
  refine ⟨tsupport (v : rationalPoints M.G → ℂ), v.hasCompactSupport, fun d O hd ho => ?_⟩
  rw [value d.val d.property, add_eq_left]
  apply hd.2
  intro y hy
  by_contra hn
  exact Set.disjoint_left.mp ho hy
    ⟨1, y, subset_tsupport (v : rationalPoints M.G → ℂ) hn, (one_smul _ _).symm⟩

end Langlands.Stabilization.Local.Twisted
