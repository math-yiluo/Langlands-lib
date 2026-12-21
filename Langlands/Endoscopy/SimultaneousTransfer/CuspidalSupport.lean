import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram
import Langlands.Endoscopy.SimultaneousTransfer.Elliptic
import Langlands.Endoscopy.SimultaneousTransfer.SourceCutoff

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F) (laws : DescentLaws.{u})

/-- The possible regular support relative to the listed proper Levi occurrences. -/
def essential : Set (Regular Z.X.α) := {i |
  (rationalTwist Z.X.α).centralizer i.val ≤ Z.X.D.ω.ker ∧
  ∀ p (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
    (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ≠ i.val}

theorem cuspidal_iff (x : Z.X.tests.Q) : x ∈ (Z.diagram laws).cuspidal ↔
    ∀ p (q : (Z.sourceLevi p).L.regular), Z.X.tests.eval ((Z.sourceLevi p).L.ambient q) x = 0 := by
  have mem (D : Diagram.{u,u,w}) (y : D.source.Q) :
      y ∈ D.cuspidal ↔ ∀ p, D.constant p y = 0 := by
    simp only [Diagram.cuspidal, Submodule.mem_iInf, LinearMap.mem_ker]
  refine (mem (Z.diagram laws) x).trans ?_
  constructor
  · intro h p q
    have hp : (Z.sourceLevi p).constant laws x = 0 := h p
    rw [← (Z.sourceLevi p).eval laws q, hp, map_zero]
  · intro h p
    change (Z.sourceLevi p).constant laws x = 0
    apply SourceRestriction.eq_of_eval (L := (Z.sourceLevi p).L) (Z.M p).d laws.separation
    intro q
    rw [(Z.sourceLevi p).eval laws q, h p q, map_zero]

theorem cut_mem (U : OrbitCut (rationalTwist Z.X.α)) {x : Z.X.tests.Q}
    (hx : x ∈ (Z.diagram laws).cuspidal) : U.project Z.X.d x ∈ (Z.diagram laws).cuspidal := by
  classical
  rw [Z.cuspidal_iff laws] at hx ⊢
  intro p q
  rw [U.eval, hx p q, ite_self]

variable (coh : Z.X.D.Coherent) (disc : DiscriminantConjugacyStatement.{u})
include coh disc

theorem essential_of_ne {x : Z.X.tests.Q} (hx : x ∈ (Z.diagram laws).cuspidal)
    (i : Regular Z.X.α) (hi : Z.X.tests.eval i x ≠ 0) : i ∈ Z.essential := by
  constructor
  · intro g hg
    have e := Source.eval_conj coh Z.X.d disc orbitalCharacter i i g hg x
    have he : ((Z.X.D.ω g)⁻¹ : ℂˣ).val = 1 := mul_right_cancel₀ hi (e.symm.trans (one_mul _).symm)
    exact inv_eq_one.mp (Units.ext he)
  · intro p q g hg
    have e := Source.eval_conj coh Z.X.d disc orbitalCharacter ((Z.sourceLevi p).L.ambient q)
      i g hg x
    rw [(Z.cuspidal_iff laws x).mp hx p q, mul_zero] at e
    exact hi e

theorem detect {x : Z.X.tests.Q} (hx : x ∈ (Z.diagram laws).cuspidal)
    (h : ∀ i ∈ Z.essential, Z.X.tests.eval i x = 0) : x = 0 := by
  apply (orbitalQuotient Z.X.tests).2
  intro i
  rw [map_zero]
  by_contra hn
  exact hn (h i (Z.essential_of_ne laws coh disc hx i hn))

theorem inversion (inverse : ∀ i ∈ Z.essential, ∃ c : (Z.diagram laws).Regular (Z.rows laws) →₀ ℂ,
    ∀ f, Z.X.tests.orbital i f = c.sum (fun j a => a * (Z.diagram laws).regularRow (Z.rows laws) j f)) :
    (Z.diagram laws).EllipticInversion (Z.rows laws) := by
  refine ⟨Z.essential, ?_, inverse⟩
  intro f hf h
  exact Z.detect laws coh disc hf h

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
