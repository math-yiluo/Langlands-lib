import Langlands.Endoscopy.SimultaneousTransfer.CuspidalSupport
import Langlands.Endoscopy.SimultaneousTransfer.StableSupport

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace TargetLevi
variable {Y V : StableSpace F} (W : TargetLevi Y V)

/-- Avoid all central translates of stable classes coming from this Levi. -/
def avoids (p : Regular Y.φ) : Prop :=
  ∀ (q : W.W.up.regular) (c : rationalPoints Y.E.C.toGrp),
    ¬ geometricConjugate Y.φ (Y.E.includeCenter c * (W.W.up.ambient q).val) p.val

theorem avoids_of_ne (laws : DescentLaws.{u}) (y : Y.tests.Q) (hy : W.restrict laws y = 0)
    (p : Regular Y.φ) (ne : Y.tests.eval p y ≠ 0) : W.avoids p := by
  intro q c h
  apply ne
  rw [Stable.eval_covariance Y.s laws.covariance Y.coherent _ _ c h,
    ← W.eval laws q, hy, map_zero, mul_zero]

end TargetLevi

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F)

abbrev upper (e : Z.Ell) := Z.Y (Z.top e)

/-- Candidate support at a top datum, using both sorts of proper restriction. -/
def stableEssential (e : Z.Ell) (p : Regular (Z.upper e).φ) : Prop :=
  (∀ r, (Z.targetLevi e r).avoids p) ∧ (∀ r, (Z.other e r).avoids p)

theorem stableEssential_of_ne (laws : DescentLaws.{u}) {y : (Z.diagram laws).Elliptic}
    (hy : y ∈ (Z.diagram laws).cuspidalTarget) (e : Z.Ell) (p : Regular (Z.upper e).φ)
    (ne : (Z.upper e).tests.eval p (y e) ≠ 0) : Z.stableEssential e p := by
  obtain ⟨hr, hi⟩ := (hy e (Set.mem_univ _)).1
  constructor
  · intro r
    apply (Z.targetLevi e r).avoids_of_ne laws (y e) _ p ne
    exact (iInf_le (fun a => LinearMap.ker ((Z.diagram laws).restrict e a)) r) hr
  · intro r
    apply (Z.other e r).avoids_of_ne laws (y e) _ p ne
    exact (iInf_le (fun a => LinearMap.ker ((Z.diagram laws).auxRestrict e a)) r) hi

/-- A sufficient geometric model for localization. The selected class space is
closed in an ambient space of invariant parameters. Only the regular classes
that can contribute to cuspidal evaluations have to land in it. -/
structure ClassChart (T : Type z) [TopologicalSpace T] where
  locus : Set T
  closed : IsClosed locus
  source : rationalPoints Z.X.G → T
  continuous : Continuous source
  invariant : ∀ g x, source ((rationalTwist Z.X.α).conj g x) = source x
  target : ∀ e, rationalPoints (Z.upper e).H → T
  continuousTarget : ∀ e, Continuous (target e)
  stable : ∀ e (p q : Regular (Z.upper e).φ), geometricConjugate (Z.upper e).φ p.val q.val →
    ∀ x, target e ((rationalTwist (Z.upper e).θ).conj x ((Z.upper e).E.project q.val)) =
      target e ((Z.upper e).E.project p.val)
  lands : ∀ e (p : (Z.main e).N.rows (Z.upper e).E), Z.stableEssential e p.val →
    target e ((Z.upper e).E.project p.val.val) ∈ locus
  matching : ∀ e (p : (Z.main e).N.rows (Z.upper e).E) (i : Regular Z.X.α),
    i.val ∈ (Z.main e).N.locus (Z.upper e).E p.val →
    source i.val = target e ((Z.upper e).E.project p.val.val) ∧
      (i ∈ Z.essential → source i.val ∈ locus)

namespace ClassChart
variable {Z} {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T) (laws : DescentLaws.{u})

def value (j : (Z.diagram laws).Regular (Z.rows laws)) : T :=
  C.target j.1 ((Z.upper j.1).E.project j.2.val.val)

def label (j : (Z.diagram laws).Regular (Z.rows laws)) : Option C.locus := by
  classical
  exact if h : C.value laws j ∈ C.locus then some ⟨C.value laws j, h⟩ else none

theorem over_iff (U : Set C.locus) (j : (Z.diagram laws).Regular (Z.rows laws)) :
    (Z.diagram laws).over (Z.rows laws) (C.label laws) U j ↔
    ∃ h : C.value laws j ∈ C.locus, (⟨C.value laws j, h⟩ : C.locus) ∈ U := by
  classical
  unfold Diagram.over label
  split
  · next h => simp [h]
  · next h => simp [h]

theorem support {y : (Z.diagram laws).Elliptic} (hy : y ∈ (Z.diagram laws).cuspidalTarget) :
    ∃ K : Set C.locus, IsCompact K ∧ ∀ j, (Z.diagram laws).regularEval (Z.rows laws) j y ≠ 0 →
      (Z.diagram laws).over (Z.rows laws) (C.label laws) K j := by
  choose K compact meets using fun e : Z.Ell => Stable.support (Z.upper e).s (y e)
  let V := ⋃ e, C.target e '' K e
  have hc : IsCompact V := isCompact_iUnion fun e => (compact e).image (C.continuousTarget e)
  refine ⟨Subtype.val ⁻¹' V, C.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hc, ?_⟩
  rintro ⟨e, p⟩ ne
  apply (C.over_iff laws _ _).mpr
  refine ⟨C.lands e p (Z.stableEssential_of_ne laws hy e p.val ne), ?_⟩
  obtain ⟨q, hq, x, hx⟩ := meets e p.val ne
  exact Set.mem_iUnion.mpr ⟨e, _, hx, C.stable e p.val q hq x⟩

end ClassChart
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
