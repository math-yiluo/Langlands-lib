import Langlands.Stabilization.Local.TwistedCuspidal
import Langlands.Stabilization.Local.TwistedMeasuredDefectProof
import Langlands.Stabilization.Local.Weighted.EndoscopicInductionProof
import Langlands.Stabilization.Local.Weighted.DescentGeometryProof
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Stabilization.Local.Weighted.SourceExtensionProof
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Descent of the measured defect and separation by projected height -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer HarmonicAnalysis
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {I : ComparisonDomain} {U : SourceLevi M R} {K : SourceLevi X R} {E : LeviTransfers K}
  {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [Fintype Λ]

namespace InducedRows

private theorem transfer_sum {A Y : Tests.{0,0}} {W : Type} [Group W] [TopologicalSpace W]
    {Idx : Type} [Fintype Idx] (B : Idx → WeightedTransfer A W)
    (D : ∀ i, Submodule ℂ (Dist (B i).target)) (J : Dist A →ₗ[ℂ] Dist Y) (b : ∀ i, D i) :
    weightedFamilySum B D (fun i => J.comp (B i).transfer.dualMap) b =
      J (leviTransferSum B D b) := by
  unfold leviTransferSum
  rw [weightedFamilySum_apply, weightedFamilySum_apply, map_sum]
  rfl

variable (T : InducedRows C I U K E V Λ)

private theorem proper (l : Λ) (hl : descentD T.aG T.aR T.aM (T.aL l) ≠ 0) :
    T.aL l ≠ T.aG := by
  intro e
  have h := ((descentGeometryLaws.{z,0} V T.aG T.aR T.aM (T.aL l) T.gm T.strict.le
    (T.gl l) (T.lr l)).1.mp hl).2
  rw [e, sup_eq_left.mpr T.gm] at h
  exact T.strict.ne h

private theorem compare (hi : LocalInductionHypotheses (ComparisonAssertion I) t L)
    (l : Λ) (hl : T.aL l ≠ T.aG) (τ : Dist R.tests) (hτ : τ ∈ sourceGeom R) :
    (T.row l).E.integral (T.row l).stable τ = (T.row l).invariant.integral τ := by
  have h := hi.1 (T.s l) (T.prior l hl) (T.lower l) (T.row l) (T.domain l hl)
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := (HaarLine.distCoord R.D.dg (sourceGeom R)).surjective ⟨τ, hτ⟩
  obtain ⟨b, hb⟩ := (HaarLine.testCoord (T.Y l).D.dg (T.Y l).tests.Q).surjective x
  have e := h a b
  change (T.row l).E.integral (T.row l).stable
      (HaarLine.distCoord R.D.dg (sourceGeom R) a).val
      (HaarLine.testCoord (T.Y l).D.dg (T.Y l).tests.Q b) =
    (T.row l).invariant.integral (HaarLine.distCoord R.D.dg (sourceGeom R) a).val
      (HaarLine.testCoord (T.Y l).D.dg (T.Y l).tests.Q b) at e
  rw [ha, hb] at e
  exact e

theorem induced (hi : LocalInductionHypotheses (ComparisonAssertion I) t L)
    (τ : Dist R.tests) (hτ : τ ∈ sourceGeom R) :
    T.c.dualMap τ ∈ sourceGeom M ∧
    C.E.integral C.stable (T.c.dualMap τ) = C.invariant.integral (T.c.dualMap τ) := by
  let J := fun l => (T.row l).E.integral (T.row l).stable
  let B := fun i => (E.levi i).entry
  let D : ∀ i, Submodule ℂ (Dist (B i).target) := fun i => stableGeom (E.levi i).Y
  let H := fun l i => (J l).comp (B i).transfer.dualMap
  have hk : ∀ l, LinearMap.ker (leviTransferSum B D) ≤
      LinearMap.ker (weightedFamilySum B D (H l)) := by
    intro l b hb
    change leviTransferSum B D b = 0 at hb
    exact (transfer_sum B D (J l) b).trans (by rw [hb, map_zero])
  have hr : τ ∈ LinearMap.range E.transfer := by
    rw [show LinearMap.range E.transfer = sourceGeom R from E.image]
    exact hτ
  obtain ⟨hm, he⟩ := endoscopicInductionLaws R.tests M.tests X.tests (WeilAt F)
    E.Idx C.E.Idx Λ (fun l => (T.Y l).tests) B (fun i => (C.E.levi i).entry)
    D (fun i => stableGeom (C.E.levi i).Y) V T.aG T.aR T.aM T.aL T.c T.f T.j T.c'
    (fun i => (C.E.ambient i).individual (C.stable i)) H C.descends hk
    T.allowed T.transfer T.individual τ hr
  constructor
  · rw [← show LinearMap.range C.E.transfer = sourceGeom M from C.E.image]
    exact hm
  rw [T.ordinary τ hτ]
  refine he.trans (Finset.sum_congr rfl ?_)
  intro l _
  by_cases hl : descentD T.aG T.aR T.aM (T.aL l) = 0
  · simp [hl]
  have e : endoscopicIntegral B D (H l) τ = J l τ := by
    obtain ⟨b, rfl⟩ := hr
    exact (endoscopicIntegral_transfer B D (H l) (hk l) b).trans (transfer_sum B D (J l) b)
  rw [e, show J l τ = _ from T.compare hi l (T.proper l hl) τ hτ]

end InducedRows

omit [CharZero F] in
private theorem orbit_geometric (R : SourceSpace F) (p : Regular R.α) :
    R.tests.eval p ∈ sourceGeom R := by
  obtain ⟨hp, e, -⟩ := (sourceExtensionLaws R).2.2.2.2 p
  rw [← e]
  exact (restrictGeom R ⟨_, hp⟩).property

omit [CharZero F] in
private theorem off_projection {c : M.tests.Q →ₗ[ℂ] R.tests.Q} (hc : NormalizedTerm U c)
    (p : Regular R.α) (a : HeightImage M.α)
    (ha : a ≠ leviHeight U.L ((twistedHeight R.α).height p.val)) :
    (c.dualMap (R.tests.eval p)).comp ((sourceChart M).component a) = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨u, rfl⟩ := (sourceChart M).almost.kernel.mkQ_surjective q
  let A := twistedHeight M.α
  let B := twistedHeight R.α
  let b := HeightChart.point a
  let f := A.slice a u
  have ef : A.compactCut b f = f := by
    apply Subtype.ext
    funext x
    change b (A.height x) * (b (A.height x) * u.val x) = b (A.height x) * u.val x
    by_cases h : A.height x = a <;> simp [b, HeightChart.point, h]
  obtain ⟨g, eg, hg⟩ := hc f
  have eq : B.compactCut (b ∘ leviHeight U.L) g = g := by
    apply Subtype.ext
    funext x
    change b (leviHeight U.L (B.height x)) * g x = g x
    rw [hg]
    exact ((leviHeightLaws U.L).2.2.2.1 M.D.ω f b x).symm.trans
      (congrArg (fun v => U.L.chart.constant M.D.ω v x) ef)
  change R.tests.eval p (c (M.tests.classOf f)) = 0
  rw [← eg]
  change (sourceChart R).value p g = 0
  rw [← eq, (sourceChart R).atHeight]
  change b (leviHeight U.L (B.height p.val)) * _ = 0
  simp [b, HeightChart.point, B, Ne.symm ha]

theorem twistedCuspidal : TwistedCuspidalStatement.{v,w,z} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A Q B I J hi hj exp
    R W K E V _ _ _ Λ _ T
  have h := ((twistedMeasuredDefect Q).2.2 B I J hi hj exp).2.2
  have hz (τ : Dist R.tests) (hτ : τ ∈ sourceGeom R) (f : tests t B.param.P.value) :
      (∑ᶠ a, (T.c.dualMap τ).comp ((sourceChart M).component a)) (epsilon C B.coord f) = 0 := by
    obtain ⟨hm, he⟩ := T.induced hi τ hτ
    rw [(h _ hm).2 f, he, sub_self]
  refine ⟨fun τ hτ => ⟨(T.induced hi τ hτ).1, (T.induced hi τ hτ).2, hz τ hτ⟩, ?_⟩
  intro f a
  apply (orbitalQuotient R.tests).2
  intro p
  rw [map_zero]
  change ((T.c.dualMap (R.tests.eval p)).comp ((sourceChart M).component a))
    (epsilon C B.coord f) = 0
  by_cases ha : a = leviHeight W.L ((twistedHeight R.α).height p.val)
  · subst a
    have e := hz (R.tests.eval p) (orbit_geometric R p) f
    rw [finsum_eq_single _ _ (off_projection T.normalized p)] at e
    exact e
  rw [off_projection T.normalized p a ha]
  rfl

end Langlands.Stabilization.Local.Twisted
