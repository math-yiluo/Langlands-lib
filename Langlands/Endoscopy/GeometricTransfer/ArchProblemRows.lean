import Langlands.Endoscopy.GeometricTransfer.ArchProblem
import Langlands.Endoscopy.GeometricTransfer.ArchStableClasses

/-! # Restriction of the normalized matching sums -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {X M : SmoothGroup F} {Y Z : SmoothTarget F}
  {U : Problem X Y} {V : Problem M Z}

/-- The matching sum in the full-centralizer coordinates, before multiplying
by the norm chart determinant. -/
def row (U : Problem X Y) (q : U.N.rows Y.E) (R : U.N.Representatives Y.E q.val)
    (f : X.tests) : ℂ := ∑ x ∈ R.reps,
  U.N.extend Y.E U.b q.val x.val * ((sourceRoot U.N x : ℂ) * sourceOrbital U.D x f)

/-- The normalized evaluation can be computed with any one transversal on this row. -/
theorem Data.eval (D : Data U) (q : U.N.rows Y.E) (R : U.N.Representatives Y.E q.val)
    (f : X.tests) :
    (Data.target U).tests.eval q.val (D.transfer (D.source.proj f)) = twistDet U.N * row U q R f := by
  classical
  let T := Function.update (reps U) q R
  have h := (D.isTransfer_for T f q).trans (row_raw U.N U.D D.neutral Y.S X.V Y.J.V (converges U)
    (auxConverges Y) T (transversals U) U.b q f)
  have ht : T q = R := Function.update_self _ _ _
  rw [ht] at h
  exact h

namespace RowComparison
variable (C : Transfer.Archimedean.Restriction U V)
  (hc : C.Compatible) (p : V.N.rows Z.E) (q : U.N.rows Y.E)
  (h : C.Q.chart.j p.val.val = q.val.val)

include hc in
/-- An absolute normalization at one matched pair propagates by the relative law. -/
theorem factor (a : V.N.Pairs Z.E) (b : U.N.Pairs Y.E) (he : C.extendsPair a b) :
    V.b a = U.b b := by
  obtain ⟨a₀, b₀, h₀, eq⟩ := hc.normalization ⟨a, b, he⟩
  have e := hc.relative a b he a₀ b₀ h₀
  rw [eq] at e
  simpa only [div_mul_cancel] using congrArg (fun t => t * U.b b₀) e

include hc h in
theorem extend (x : Regular M.α) (y : Regular X.α) (hx : x.val ∈ V.N.locus Z.E p.val)
    (hy : y.val ∈ U.N.locus Y.E q.val) (hj : C.P.j x.val = y.val) :
    V.N.extend Z.E V.b p.val x.val = U.N.extend Y.E U.b q.val y.val := by
  rw [NormData.extend, NormData.extend, dite_eq_left hx, dite_eq_left hy]
  exact congrArg Units.val (factor C hc _ _ ⟨h, hj⟩)

/-- Compare the two weighted source integrals on a single common orbit. -/
theorem source (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{u})
    (f : X.tests) (g : M.tests) (hg : g.val = C.P.constant U.D.ω f.val)
    (x : Regular M.α) (y : Regular X.α)
    (ho : OrbitComparison C.P U.D.toMeasures V.D.toMeasures y x (sourceRoot U.N y) (sourceRoot V.N x)) :
    (sourceRoot V.N x : ℂ) * sourceOrbital V.D x g =
      (sourceRoot U.N y : ℂ) * sourceOrbital U.D y f := by
  let _ := rationalPoint_t2Space F X.G
  let _ := rationalPoint_locallyCompactSpace F X.G
  let _ := rationalPoint_t2Space F M.G
  let _ := rationalPoint_locallyCompactSpace F M.G
  obtain ⟨t, ht⟩ := y
  obtain ⟨hj, ⟨e, he, hm⟩, a, ha, hd⟩ := ho
  change C.P.j x.val = t at hj
  subst t
  let y : Regular X.α := ⟨C.P.j x.val, ht⟩
  change _ * orbital (rationalTwist M.α) x.val le_rfl (V.D.orbit x) V.D.ω g.val =
    _ * orbital (rationalTwist X.α) y.val le_rfl (U.D.orbit y) U.D.ω f.val
  rw [hg, C.character]
  exact orbit _ _ C.P U.D.dg V.D.dg C.source x.val _ _ (V.D.orbit x) (U.D.orbit y) e he hm
    le_rfl le_rfl a _ _ ha hd U.D.ω U.D.continuous C.radical f.val f.property.1.continuous
    (converges U y f)

include hc h in
/-- Lift a lower transversal and identify the two sums, including the empty locus. -/
theorem lift (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{u})
    (f : X.tests) (g : M.tests) (hg : g.val = C.P.constant U.D.ω f.val)
    (R : V.N.Representatives Z.E p.val) :
    ∃ S : U.N.Representatives Y.E q.val, row V p R g = row U q S f := by
  classical
  have c := (hc.classes p q h).1
  choose r hj hs ho using fun x : ↥R.reps => c.lift x.val (R.classes.mem x)
  have hu (x y : ↥R.reps) (a : rationalPoints X.G)
      (ha : (rationalTwist X.α).conj a (r x).val = (r y).val) : x = y := by
    apply R.classes.separates x y
    exact c.reflects _ (R.classes.mem x) _ (R.classes.mem y)
      ⟨a, Subgroup.mem_top _, by rw [hj, hj]; exact ha⟩
  let S : U.N.Representatives Y.E q.val := {
    reps := Finset.univ.image r
    classes := {
      mem := by
        rintro ⟨y, hy⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact hs x
      covers := by
        intro y hy
        obtain ⟨x, hx, a, _, ha⟩ := c.covers y hy
        obtain ⟨t, m, _, hm⟩ := R.classes.covers x hx
        refine ⟨⟨r t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩, C.P.i m * a,
          Subgroup.mem_top _, ?_⟩
        have hm' : (rationalTwist X.α).conj (C.P.i m) (C.P.j t.val.val) = C.P.j x := by
          rw [← hm, TwistedSpace.conj, ← map_inv, ← C.P.left, ← C.P.right]
          rfl
        change (rationalTwist X.α).conj _ (r t).val = y
        rw [TwistedSpace.conj_mul, ← hj, hm', ha]
      separates := by
        rintro ⟨z, hz⟩ ⟨t, ht⟩ ⟨a, _, ha⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        exact Subtype.ext (congrArg r (hu x y a ha)) } }
  have hi : Function.Injective r := by
    intro x y he
    apply hu x y 1
    rw [SimultaneousTransfer.ParabolicChart.conj_one, he]
  refine ⟨S, ?_⟩
  unfold row
  dsimp only [S]
  rw [Finset.sum_image hi.injOn, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [extend C hc p q h x.val (r x) (R.classes.mem x) (hs x) (hj x),
    source C orbit f g hg x.val (r x) (ho x)]

end RowComparison
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
