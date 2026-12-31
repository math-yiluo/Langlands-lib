import Langlands.Endoscopy.GeometricTransfer.ArchStableRestriction
import Langlands.Endoscopy.GeometricTransfer.ArchStableCovariance
import Langlands.Endoscopy.Transfer.ArchimedeanConstantTerm

/-! # Transport of stable transversals along a parabolic chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {Y Z : SmoothTarget F}
  (P : Transfer.Archimedean.AuxiliaryParabolic Y.E Z.E)
  (q : Regular Y.J.α) (p : Regular Z.J.α)

/-- The target part of the class comparison, before choosing transversals. -/
def StableComparison : Prop :=
  ClassComparison (X := Y.J) (M := Z.J) P.chart
    {x | geometricConjugate Z.J.α p.val x} {y | geometricConjugate Y.J.α q.val y}
    (fun y x => OrbitComparison P.chart Y.S.toMeasures Z.S.toMeasures y x
      (targetRoot q) (targetRoot p))

namespace StableComparison
variable {P q p}

private theorem conj_embedding (m : rationalPoints Z.J.G) (y : rationalPoints Z.J.G) :
    (rationalTwist Y.J.α).conj (P.chart.i m) (P.chart.j y) =
      P.chart.j ((rationalTwist Z.J.α).conj m y) := by
  rw [TwistedSpace.conj, ← map_inv, ← P.chart.left, ← P.chart.right]
  rfl

/-- Embed the entire lower transversal, retaining regularity and the orbit comparison. -/
theorem transport (h : P.chart.j p.val = q.val) (c : StableComparison P q p)
    (D : StableRepresentatives Z.J.α p) :
    ∃ R : StableRepresentatives Y.J.α q, P.Common Y.S Z.S q p R D := by
  classical
  choose r hj hs hc using fun x : ↥D.reps =>
    ClassComparison.lift c x.val (D.stable x.val x.property)
  have hu (x y : ↥D.reps) (g : rationalPoints Y.J.G)
      (hg : (rationalTwist Y.J.α).conj g (r x).val = (r y).val) : x = y := by
    obtain ⟨m, _, hm⟩ := ClassComparison.reflects c x.val.val (D.stable x.val x.property)
      y.val.val (D.stable y.val y.property) ⟨g, Subgroup.mem_top _, by rw [hj, hj]; exact hg⟩
    exact Subtype.ext (D.unique _ x.property _ y.property m hm)
  let R : StableRepresentatives Y.J.α q := {
    reps := Finset.univ.image r
    stable := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact hs x
    covers := by
      intro z hz
      obtain ⟨t, ht, g, _, hg⟩ := ClassComparison.covers c z hz
      obtain ⟨x, hx, m, hm⟩ := D.covers t ht
      let a : ↥D.reps := ⟨x, hx⟩
      refine ⟨r a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, P.chart.i m * g, ?_⟩
      rw [TwistedSpace.conj_mul, ← hj a, conj_embedding (P := P)]
      change (rationalTwist Y.J.α).conj g (P.chart.j ((rationalTwist Z.J.α).conj m x.val)) = z
      rw [hm, hg]
    unique := by
      intro z hz t ht g hg
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
      exact congrArg r (hu x y g hg) }
  let f : ↥D.reps → ↥R.reps := fun x => ⟨r x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply hu x y 1
      rw [SimultaneousTransfer.ParabolicChart.conj_one]
      exact congrArg (fun z : ↥R.reps => z.val.val) hxy
    · rintro ⟨z, hz⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨x, rfl⟩
  exact ⟨R, h, Equiv.ofBijective f hf, hc⟩

/-- The comparison now works for an independently chosen ambient transversal. -/
theorem evaluation (A : AuxTerm P Y.S Z.S Y.J.V Z.J.V)
    (hi : P.chart.Iwasawa Y.S.dg Z.S.dg) (coh : Y.S.Coherent)
    (hs : StableConverges Y.S Y.J.V) (ht : StableConverges Z.S Z.J.V)
    (R : ∀ x : Regular Y.J.α, StableRepresentatives Y.J.α x)
    (L : ∀ y : Regular Z.J.α, StableRepresentatives Z.J.α y)
    (h : P.chart.j p.val = q.val) (c : StableComparison P q p)
    (f : (aux Y.S Y.J.V).tests) :
    stable Z.S Z.J.V ht L p (A.raw f) = stable Y.S Y.J.V hs R q f := by
  obtain ⟨U, hu⟩ := transport h c (L p)
  have he : stableOrbitalIntegral Y.S q U (toAux Y.S Y.J.V f) =
      stableOrbitalIntegral Y.S q (R q) (toAux Y.S Y.J.V f) := by
    simpa using raw_stable_translate Y.S Y.J.V coh q q (R q) U 1 (self_translate Y.E q)
      (toAux Y.S Y.J.V f)
  rw [stable_apply Z.S Z.J.V ht L p _ (projected_root Z.E p (L p)),
    stable_apply Y.S Y.J.V hs R q _ (projected_root Y.E q (R q)), A.toAux_raw,
    A.compare hi q p U (L p) hu, he]

end StableComparison

namespace CompatibleChart
variable {X M : SmoothGroup F} {U : Problem X Y} {V : Problem M Z}
  (C : Transfer.Archimedean.Restriction U V)

/-- The common norm rows, viewed inside the full set of regular Levi indices. -/
def locus : Set (Regular Z.J.α) := Subtype.val '' C.common

theorem dense (hr : Dense (V.N.rows Z.E)) (hc : Dense C.common) : Dense (locus C) := by
  have h : DenseRange (fun p : V.N.rows Z.E => p.val) := hr.denseRange_val
  exact h.dense_image continuous_subtype_val hc

/-- The two class comparisons in a compatible chart supply stable descent on every
common norm row, regardless of the target transversals. -/
theorem stable (hc : C.Compatible) (A : AuxTerm C.Q Y.S Z.S Y.J.V Z.J.V)
    (coh : Y.S.Coherent) (hs : StableConverges Y.S Y.J.V) (ht : StableConverges Z.S Z.J.V)
    (R : ∀ x : Regular Y.J.α, StableRepresentatives Y.J.α x)
    (L : ∀ y : Regular Z.J.α, StableRepresentatives Z.J.α y)
    (p : V.N.rows Z.E) (q : U.N.rows Y.E) (h : C.Q.chart.j p.val.val = q.val.val)
    (f : (aux Y.S Y.J.V).tests) :
    ArchIntegrals.stable Z.S Z.J.V ht L p.val (A.raw f) =
      ArchIntegrals.stable Y.S Y.J.V hs R q.val f :=
  StableComparison.evaluation A C.target coh hs ht R L h (hc.classes p q h).2 f

end CompatibleChart
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
