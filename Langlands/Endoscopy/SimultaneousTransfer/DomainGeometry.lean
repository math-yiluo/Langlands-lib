import Langlands.Endoscopy.SimultaneousTransfer.CuspidalLeviRows
import Langlands.Endoscopy.SimultaneousTransfer.DomainCriterion

/-! # Geometric and cuspidal inputs to the elliptic indicator criterion -/
noncomputable section
universe u w z t v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace LocalFamily.Grading
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Z : LocalFamily.{u,w} F} (A : Z.Grading) (R : RowLaws.{u}) (C : Z.Compatible)

local notation "d" => R.toDescentLaws

/-- Compare representative constant terms directly, before any transfer on the Levis. -/
theorem sourceSeparation_of_geometry (geo : A.SourceGeometry) : A.SourceSeparation R := by
  have compare (x : Z.transferDomain) (p r : Z.Proper) (q : (Z.sourceLevi p).L.regular)
      (s : (Z.sourceLevi r).L.regular) (g : rationalPoints Z.X.G)
      (hg : (rationalTwist Z.X.α).conj g ((Z.sourceLevi r).L.ambient s).val =
        ((Z.sourceLevi p).L.ambient q).val) :
      (Z.M p).tests.eval q.val ((Z.sourceLevi p).constant d x.val) =
        ((Z.X.D.ω g)⁻¹ : ℂˣ).val * (Z.M r).tests.eval s.val ((Z.sourceLevi r).constant d x.val) := by
    rw [(Z.sourceLevi p).eval, (Z.sourceLevi r).eval]
    exact Source.eval_conj geo.coherent Z.X.d R.conjugacy orbitalCharacter _ _ g hg x.val
  constructor
  · intro n x h p
    apply geo.cusp p.val p.property.1
    · intro q r hr s g hg
      have hz := h r (lt_of_eq_of_lt p.property.2.symm hr)
      exact (compare x p.val r q s g hg).trans (by rw [hz, map_zero, mul_zero])
    · exact compare x p.val p.val
  · intro n x h hz r hr
    rcases hr.eq_or_lt with he | he
    · apply SourceRestriction.eq_of_eval (L := (Z.sourceLevi r).L) (Z.M r).d (d).separation
      intro q
      obtain ⟨p, hp, deg, s, g, hg⟩ := geo.cover r q
      have zero : (Z.sourceLevi p).constant d x.val = 0 := hz ⟨p, hp, deg.trans he.symm⟩
      exact (compare x r p q s g hg).trans (by
        rw [zero, map_zero, mul_zero]
        exact (map_zero ((Z.M r).tests.eval q.val)).symm)
    · exact h r he

/-- Vanishing along further restrictions follows from the simultaneous equations. -/
theorem targetLeading_of_geometry (geo : A.TargetGeometry d) : A.TargetLeading R := by
  intro n y below p i hi
  rcases Z.covered i with ⟨e, he⟩ | ⟨e, r, hr⟩
  · exact (Option.some_ne_none _ (hi.symm.trans ((Z.top_iff i).mpr ⟨e, he⟩))).elim
  subst i
  apply geo e r p.val hi
  intro V W h
  rw [p.property.2] at h
  apply h
  rintro q ⟨hq, k, out⟩
  have ht : (Z.targetLevi e r).restrict d (y.val (Z.top e)) = y.val (Z.pair e r) := y.property.2.1 e r
  rw [← ht]
  apply (W.eval d ⟨q, hq⟩ _).trans
  apply ((Z.targetLevi e r).eval d ⟨_, k⟩ _).trans
  apply not_ne_iff.mp
  intro ne
  apply out
  exact ⟨fun s => (Z.other e s).avoids_of_ne d _ (y.property.2.2 e s) _ ne,
    fun s a ha hna => (Z.targetLevi e s).avoids_of_ne d _
      ((y.property.2.1 e s).trans (below a _ ha hna)) _ ne⟩

/-- Proper input confined to the cuspidal domain of each representative. -/
structure CuspidalComparison (p : Z.Proper) where
  M : LocalFamily.{u,w} F
  L : Z.LeviRows d A p M
  fixed : L.FixedDomain
  stable : L.StableDomain
  inv : (M.diagram d).EllipticInversion (M.rows d)
  Ω : Type z
  [top : TopologicalSpace Ω]
  π : (M.diagram d).Regular (M.rows d) → Option Ω
  compare : (M.diagram d).LocalComparison (M.rows d) π

variable (B : ∀ p ∈ A.reps, A.CuspidalComparison.{u,w,z} R p)

include B in
theorem genericDetection_of_cuspidal : A.GenericDetection := by
  intro p hp a ha hz
  let b := B p hp
  exact b.L.detect_generic R.locallyConstant b.fixed b.inv ha hz

include B in
theorem genericLifting_of_cuspidal : A.GenericLifting R := by
  intro p hp y hy
  let b := B p hp
  let _ := b.top
  obtain ⟨a, h⟩ := b.L.lift_fixed b.stable b.inv b.compare (y := y) hy
  exact ⟨a, fun i => (Z.lower p i.val i.property).generic_of_solves (h i)⟩

include B C in
/-- The simultaneous image problem with geometric leading terms and only cuspidal
proper comparisons reduces to the singular elliptic indicators. -/
theorem nonarchimedean_iff_of_geometry
    (src : A.SourceGeometry) (tgt : A.TargetGeometry d)
    {U : Type t} [TopologicalSpace U] [ZeroDimensionalSpace U]
    {P : OrbitParameter Z.X.α U} (g : A.SourceGerms P)
    (inv : (Z.diagram d).EllipticInversion (Z.rows d))
    {Ω : Type v} [TopologicalSpace Ω] {π : (Z.diagram d).Regular (Z.rows d) → Option Ω}
    (h : (Z.diagram d).LocalComparison (Z.rows d) π)
    (var : ∀ e, (Z.main e).SliceVariation) :
    NonarchimedeanStatement (Z.diagram d) (Z.rows d) ↔
      ∀ e, LocalIndicators (Z.main e).singularSources (· ∈ (Z.main e).solvableTests) :=
  A.nonarchimedean_iff_indicators R C (A.sourceSeparation_of_geometry R src)
    (A.genericDetection_of_cuspidal R B) inv src.finite g (A.targetLeading_of_geometry R tgt)
    (A.genericLifting_of_cuspidal R B) h var

end LocalFamily.Grading
end Langlands.Endoscopy.SimultaneousTransfer
