import Langlands.Endoscopy.SimultaneousTransfer.StableRange
import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Localization of stable tests at a projected geometric class -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.StableSpace
open Langlands.GroupScheme QuotientIntegration Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Y : StableSpace F)

/-- Projections of the rational points geometrically conjugate to a given lift. -/
def projectedClass (p : Regular Y.φ) : Set (rationalPoints Y.H) :=
  Y.E.project '' {y | geometricConjugate Y.φ p.val y}

theorem act_mem (p q : Regular Y.φ) (hq : q ∈ (Y.S.representatives p).reps)
    (x : rationalPoints Y.H) : Y.E.project (Y.S.action.act x q.val) ∈ Y.projectedClass p := by
  refine ⟨_, ?_, rfl⟩
  obtain ⟨g, rfl⟩ := Y.S.action.surjective x
  rw [Y.S.action.lifted]
  exact geometricConjugate_conj ((Y.S.representatives p).stable q hq) g

theorem isClosed_projectedClass [CharZero F] (p : Regular Y.φ) : IsClosed (Y.projectedClass p) := by
  let orbit := fun q : Regular Y.φ =>
    cosetOrbit (rationalTwist Y.θ) (Y.E.project q.val) (Y.S.projection q).le
  have proper (q) : IsProperMap (orbit q) := semisimpleOrbitProper Y.H
    Y.E.downstairs.isConnectedReductive _ Y.E.innerDown.finiteGeometricOuterOrder _
    (Y.S.projection q).toSemisimpleModel (Y.S.projection q).le
  have eq : Y.projectedClass p = ⋃ q ∈ (Y.S.representatives p).reps, Set.range (orbit q) := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨q, hq, g, hg⟩ := (Y.S.representatives p).covers y hy
      refine Set.mem_iUnion₂.mpr ⟨q, hq, Quotient.mk _ (Y.E.project g), ?_⟩
      change (rationalTwist Y.θ).conj _ _ = _
      rw [← Y.S.action.projects, Y.S.action.lifted, hg]
    · intro ha
      obtain ⟨q, hq, t, rfl⟩ := Set.mem_iUnion₂.mp ha
      obtain ⟨x, rfl⟩ := Quotient.exists_rep t
      have h := Y.act_mem p q hq x
      rw [Y.S.action.projects] at h
      exact h
  rw [eq]
  exact isClosed_biUnion_finset fun q _ => (proper q).isClosedMap.isClosed_range

/-- Cut a test by a projected set. Local constancy of membership is only needed
where the test is nonzero. -/
def restrictTest (g : Y.tests.Test) (V : Set (rationalPoints Y.H))
    (h : ∀ y, g.val y ≠ 0 → ∀ᶠ z in 𝓝 y, Y.E.project z ∈ V ↔ Y.E.project y ∈ V) :
    Y.tests.Test := by
  classical
  let U := Y.E.project ⁻¹' V
  refine ⟨U.indicator g.val, ?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    by_cases hy : g.val y = 0
    · filter_upwards [g.property.1.eventually_eq y] with z hz
      simp [Set.indicator, hz, hy]
    filter_upwards [g.property.1.eventually_eq y, h y hy] with z hz hm
    simp [Set.indicator, U, hm, hz]
  · intro c y
    have hc : Y.E.project (Y.E.includeCenter c) = 1 := by
      change Y.E.includeCenter c ∈ Y.E.project.ker
      rw [Y.S.action.kernel]
      exact ⟨c, rfl⟩
    simp [Set.indicator, U, map_mul, hc, g.property.2.1, mul_ite]
  obtain ⟨K, hk, hs⟩ := g.property.2.2
  refine ⟨K, hk, fun y hy => hs y ?_⟩
  exact fun he => hy (by simp [Set.indicator, he])

variable {Y} {g : Y.tests.Test} {V : Set (rationalPoints Y.H)}
  {h : ∀ y, g.val y ≠ 0 → ∀ᶠ z in 𝓝 y, Y.E.project z ∈ V ↔ Y.E.project y ∈ V}

theorem mem_of_restrictTest_ne_zero {y} (hy : (Y.restrictTest g V h).val y ≠ 0) :
    Y.E.project y ∈ V ∧ g.val y ≠ 0 := by
  change (Y.E.project ⁻¹' V).indicator g.val y ≠ 0 at hy
  by_cases hm : y ∈ Y.E.project ⁻¹' V
  · rw [Set.indicator_of_mem hm] at hy
    exact ⟨hm, hy⟩
  exact (hy (Set.indicator_of_notMem hm _)).elim

theorem orbital_congr (p : Regular Y.φ) {b : Y.tests.Test}
    (he : ∀ y, Y.E.project y ∈ Y.projectedClass p → g.val y = b.val y) :
    Y.tests.orbital p g = Y.tests.orbital p b := by
  change (∑ q ∈ (Y.S.representatives p).reps, Y.S.normalized Y.s q) g =
    (∑ q ∈ (Y.S.representatives p).reps, Y.S.normalized Y.s q) b
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q hq
  have eq : Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q) g =
      Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q) b := by
    funext t
    obtain ⟨x, rfl⟩ := Quotient.exists_rep t
    exact he _ (Y.act_mem p q hq x)
  change sqrtDiscriminant Y.θ (Y.E.project q.val) •
    (∫ t, Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q) g t ∂(Y.S.measures q).ν) = _
  rw [eq]
  rfl

theorem orbital_restrictTest (p : Regular Y.φ) (P : Prop) [Decidable P]
    (hp : ∀ x ∈ Y.projectedClass p, x ∈ V ↔ P) :
    Y.tests.orbital p (Y.restrictTest g V h) = if P then Y.tests.orbital p g else 0 := by
  split
  · next ht =>
    apply orbital_congr
    exact fun y hy => Set.indicator_of_mem (show y ∈ Y.E.project ⁻¹' V from (hp _ hy).mpr ht) _
  · next ht =>
    rw [← map_zero (Y.tests.orbital p)]
    apply orbital_congr
    exact fun y hy => Set.indicator_of_notMem
      (show y ∉ Y.E.project ⁻¹' V from mt (hp _ hy).mp ht) g.val

variable (Y)

theorem localize [CharZero F] (p : Regular Y.φ) (g : Y.tests.Test)
    {U : Set (rationalPoints Y.H)} (ho : IsOpen U) (hu : Y.projectedClass p ⊆ U) :
    ∃ b : Y.tests.Test, Y.tests.orbital p b = Y.tests.orbital p g ∧
      ∀ y, b.val y ≠ 0 → Y.E.project y ∈ U := by
  let : TotallyDisconnectedSpace (rationalPoints Y.H) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F Y.H.X
  obtain ⟨K, hk, hs⟩ := g.property.2.2
  obtain ⟨V, hv, hsub, hin⟩ := HarmonicAnalysis.SchwartzBruhat.exists_isClopen_between
    (hk.inter_right (Y.isClosed_projectedClass p)) ho (fun _ hx => hu hx.2)
  have h (y) (_ : g.val y ≠ 0) : ∀ᶠ z in 𝓝 y, Y.E.project z ∈ V ↔ Y.E.project y ∈ V := by
    by_cases hy : Y.E.project y ∈ V
    · filter_upwards [Y.E.continuous_project.continuousAt.preimage_mem_nhds
        (hv.isOpen.mem_nhds hy)] with z hz
      exact iff_of_true hz hy
    filter_upwards [Y.E.continuous_project.continuousAt.preimage_mem_nhds
      (hv.isClosed.isOpen_compl.mem_nhds hy)] with z hz
    exact iff_of_false hz hy
  refine ⟨Y.restrictTest g V h, orbital_congr p ?_,
    fun y hy => hin (mem_of_restrictTest_ne_zero hy).1⟩
  intro y hy
  change (Y.E.project ⁻¹' V).indicator g.val y = g.val y
  by_cases he : g.val y = 0
  · simp [Set.indicator, he]
  exact Set.indicator_of_mem (show y ∈ Y.E.project ⁻¹' V from hsub ⟨hs y he, hy⟩) _

end Langlands.Endoscopy.SimultaneousTransfer.StableSpace
