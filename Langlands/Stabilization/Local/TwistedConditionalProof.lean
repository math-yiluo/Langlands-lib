import Langlands.Stabilization.Local.TwistedConditional
import Langlands.Stabilization.Local.TwistedMeasuredDefectProof
import Langlands.Stabilization.Local.ConditionalComparisonProof
import Langlands.Stabilization.Local.CompactClassProof
import Langlands.Stabilization.Local.Schwartz.CuspidalVanishingProof

/-! # Regular comparison, finite Fourier inversion and the measured compact link -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis Spectral Chamber Schwartz GMFamily EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
  {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
  {A : StableCoordinates M}

namespace MeasuredPair

private theorem agree (h : EndoscopicWeightedIdentityRegular C)
    (δ : Dist M.tests) (hd : δ ∈ regularGeom L) (f : X.tests.Q) :
    C.E.integral C.stable δ f = C.invariant.integral δ f := by
  obtain ⟨u, hu⟩ := (HaarLine.distCoord M.D.dg (regularGeom L)).surjective ⟨δ, hd⟩
  obtain ⟨v, hv⟩ := (HaarLine.testCoord X.D.dg X.tests.Q).surjective f
  have e := h u v
  change C.E.integral C.stable (HaarLine.distCoord M.D.dg (regularGeom L) u).val
      (HaarLine.testCoord X.D.dg X.tests.Q v) =
    C.invariant.integral (HaarLine.distCoord M.D.dg (regularGeom L) u).val
      (HaarLine.testCoord X.D.dg X.tests.Q v) at e
  rw [hu, hv] at e
  exact e

variable (R : MeasuredPair.{v,w} C A P O)

private theorem split_zero (h : EndoscopicWeightedIdentityRegular C)
    (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M) (f : X.tests.Q) :
    R.correction p hp f + (sourceChart M).almost.eval p.val (R.difference f) = 0 := by
  obtain ⟨hp', e⟩ := (twistedMeasuredDefect R).1 p
  rw [← e]
  exact sub_eq_zero.mpr (agree h _ (((sourceStabilityLaws M X).1 L).2 p) f)

private theorem finite_support (h : EndoscopicWeightedIdentityRegular C) (f : X.tests.Q) :
    ∃ s, R.Captures f s ∧ R.difference f = (sourceChart M).ofCompact
      (∑ y ∈ s, (sourceChart M).component y (R.difference f)) := by
  obtain ⟨K, hk, bound⟩ := (twistedMeasuredDefect R).2.1 f
  let _ : TopologicalSpace (HeightImage M.α) := ⊥
  let _ : DiscreteTopology (HeightImage M.α) := ⟨rfl⟩
  have fin := (hk.image A.loc.continuous).finite_of_discrete
  let s := fin.toFinset
  have hs : R.Captures f s := by
    intro p hp
    let y := (sourceChart M).ht p
    let q := R.difference f
    have det := (twistedDetection twistedDimension twistedSupport L A.coord).1
    have aux (i) (hi : i ∈ L.L.regular) (_ : A.coord.index i ∈ Set.univ) :
        M.tests.eval i ((sourceChart M).component y q) = 0 := by
      change (sourceChart M).compact.eval i _ = 0
      rw [OrbitalChart.eval_component]
      by_cases he : (sourceChart M).ht i = y
      · have hn : A.coord.index i ∉ K := by
          intro hiK
          apply hp
          exact fin.mem_toFinset.mpr ⟨A.coord.index i, hiK,
            (A.coord.param.factor i).symm.trans he⟩
        let j : L.L.regular := ⟨i, hi⟩
        obtain ⟨hj, -⟩ := (twistedMeasuredDefect R).1 j
        have hv := R.split_zero h j hj f
        rw [bound j hn hj, zero_add] at hv
        exact mul_eq_zero_of_right _ hv
      simp [HeightChart.point, he]
    have hv := det Set.univ isOpen_univ ((sourceChart M).component y q) aux p (Set.mem_univ _)
    change (sourceChart M).compact.eval p ((sourceChart M).component y q) = 0 at hv
    simpa only [OrbitalChart.eval_component, HeightChart.point, y, ite_true, one_mul] using hv
  exact ⟨s, hs, (OrbitalChart.compactClass (sourceChart M)).1 _ _ hs⟩

private theorem difference_eq (f : X.tests.Q) :
    R.difference f = R.theta f - R.thetaE f :=
  R.bottom.symm.map_sub _ _

private theorem zero_term {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : R.ThetaDescent E) (f : X.tests.Q)
    (x : M.tests.Q) (hx : R.difference f = (sourceChart M).ofCompact x) :
    B.τ (B.c x) = 0 := by
  refine (B.restrict x).symm.trans ?_
  rw [← hx, R.difference_eq, map_sub, B.ordinary, B.endoscopic]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : descentD B.aG B.aY B.aM (B.aL l) = 0
  · simp [h]
  rw [B.lower l h]

private theorem zero_trace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (neg : ∀ r ∈ Φ, -r ∈ Φ) (full : FullLattice Λ) (e : HeightImage M.α ≃+ Λ)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (ω : parabolics Φ a → a → ℝ) (part : IsPartition ω)
    (χ : Dist M.tests) (f : X.tests.Q) (s : Finset (HeightImage M.α))
    (hd : LinkPair.TraceDifference σ ω (R.polynomial e χ f s)) :
    χ (∑ y ∈ s, (sourceChart M).component y (R.difference f)) = 0 := by
  let g := R.polynomial e χ f s
  have reg : g ∈ Spectral.regular Λ := by
    exact Subalgebra.sum_mem _ fun y _ =>
      Subalgebra.smul_mem _ (show monomial (e y) ∈ Spectral.regular Λ from
        Algebra.subset_adjoin ⟨e y, rfl⟩) _
  obtain ⟨ν, hv⟩ := LinkPair.commonShift a neg full σ ω g hd
  obtain ⟨-, -, inv, shift⟩ := regularChamber full σ g reg
  rw [shift ω part ν] at hv
  have zero := inv (point Λ 0)
  rw [hv] at zero
  have eval : g (point Λ 0) = χ (∑ y ∈ s, (sourceChart M).component y (R.difference f)) := by
    unfold g polynomial
    erw [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change χ ((sourceChart M).component y (R.difference f)) * monomial (e y) (point Λ 0) = _
    simp [monomial, point]
  rw [← eval]
  simpa using zero

private theorem compact_equal (h : EndoscopicWeightedIdentityRegular C)
    (he : R.thetaE = R.theta) (hr : R.OnRegular)
    (d : sourceGeom M) (hd : d.val ∈ regularGeom L) :
    R.link.compact d.val = (P.compact S ⊤ d).comp R.top.toLinearMap := by
  obtain ⟨I, hi, -, -, -, link⟩ := twistedInvariant P R.presentation O
  obtain ⟨proper, top⟩ := hr I hi d hd
  apply LinearMap.ext
  intro f
  change R.link.compact d.val f = P.compact S ⊤ d (R.top f)
  rw [R.link.compact_apply, link, Finset.filter_true_of_mem (fun _ _ => le_top)]
  have maps (l : N) : R.link.θ l f = S.compactTheta (O.φ l) ⊤ (R.top f) := by
    by_cases hl : l = ⊥
    · subst l
      exact R.bottom.symm.injective (LinearMap.congr_fun he f)
    exact R.above l hl f
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = ⊤
  · subst l
    rw [← maps, R.diagonal, (top f).1, (top f).2]
    exact agree h _ hd f
  rw [proper l hl, maps]

end MeasuredPair

theorem twistedConditional : TwistedConditionalStatement.{v,w} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R h
  refine ⟨R.finite_support h, ?_⟩
  intro E _ _ _ Φ a Λ neg full e σ _ _ ω part J Rep B χ trace sep
  have hz (f) : R.difference f = 0 := by
    obtain ⟨s, hs, eq⟩ := R.finite_support h f
    let x := ∑ y ∈ s, (sourceChart M).component y (R.difference f)
    have hx : x = 0 := sep x (fun j => R.zero_term (B j) f x eq)
      (fun ρ => R.zero_trace neg full e σ ω part (χ ρ) f s (trace ρ f s hs))
    exact eq.trans ((congrArg (sourceChart M).ofCompact hx).trans (map_zero _))
  have he : R.thetaE = R.theta := by
    apply LinearMap.ext
    intro f
    exact (sub_eq_zero.mp ((R.difference_eq f).symm.trans (hz f))).symm
  refine ⟨he, ?_, R.compact_equal h he⟩
  intro p hp
  apply LinearMap.ext
  intro f
  have e := R.split_zero h p hp f
  rw [hz, map_zero, add_zero] at e
  exact e

end Langlands.Stabilization.Local.Twisted
