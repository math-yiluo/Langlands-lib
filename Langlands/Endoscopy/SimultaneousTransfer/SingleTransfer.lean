import Langlands.Endoscopy.SimultaneousTransfer.StableCutoff
import Langlands.Endoscopy.SimultaneousTransfer.SourcePatching
import Langlands.Endoscopy.SimultaneousTransfer.ClassCutoff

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
  [IsNonarchimedeanLocalField F] {T : Type z} [TopologicalSpace T]

namespace LocalMatching
variable {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y)

/-- Common parameters for the strongly regular matching equations. -/
structure Parameters (T : Type z) [TopologicalSpace T] where
  source : OrbitParameter X.α T
  target : StableParameter Y.E T
  matching : ∀ p : A.N.rows Y.E, ∀ i : Regular X.α, i.val ∈ A.N.locus Y.E p.val →
    source.value i.val = target.value (Y.E.project p.val.val)

namespace Parameters
variable {A} (C : A.Parameters T)

abbrev value (p : A.N.rows Y.E) : T := C.target.value (Y.E.project p.val.val)

/-- Local existence for each source test around one parameter at a time. -/
def Germs : Prop := ∀ f : X.tests.Test, ∀ t : T,
  ∃ V : Set T, t ∈ V ∧ IsOpen V ∧ ∃ g : Y.tests.Test,
    ∀ p : A.N.rows Y.E, C.value p ∈ V → Y.tests.orbital p.val g = A.rows.row p f

theorem support (f : X.tests.Test) : ∃ K : Set T, IsCompact K ∧
    ∀ p : A.N.rows Y.E, A.rows.row p f ≠ 0 → C.value p ∈ K := by
  obtain ⟨K, compact, bound⟩ := C.source.support X.d (X.tests.classOf f)
  refine ⟨K, compact, ?_⟩
  intro p ne
  by_contra hn
  apply ne
  apply A.row_zero
  intro i hi
  by_contra h
  apply hn
  rw [value, ← C.matching p i hi]
  exact bound i h

theorem existsMatches [ZeroDimensionalSpace T] (localSol : C.Germs) : A.rows.ExistsMatches := by
  intro f
  refine glueEvaluations C.value (fun p => Y.tests.orbital p.val)
    (fun {_} h g => C.target.cut (S := Y.S) h g) ?_ (fun p => A.rows.row p f)
    (C.support f) (localSol f)
  intro U h g p dec
  exact C.target.orbital Y.s h g p.val

end Parameters

/-- A parameter space for a single occurrence, including the local solutions. -/
structure LocalSolutions where
  T : Type z
  [topology : TopologicalSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : A.Parameters T
  germs : chart.Germs

theorem LocalSolutions.existsMatches {A : LocalMatching X Y} (G : A.LocalSolutions) :
    A.rows.ExistsMatches := by
  let _ := G.topology
  let _ := G.zeroDim
  exact G.chart.existsMatches G.germs

end LocalMatching

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F}

/-- The same source parameters that label the elliptic comparison can serve
    for each of the top matching problems, without restricting to the locus. -/
def ClassChart.parameters (C : Z.ClassChart T) (e : Z.Ell) : (Z.main e).Parameters T where
  source := ⟨C.source, C.continuous, C.invariant⟩
  target := ⟨C.target e, C.continuousTarget e, C.stable e⟩
  matching p i h := (C.matching e p i h).1

theorem ClassChart.topExists [ZeroDimensionalSpace T] (C : Z.ClassChart T)
    (h : ∀ e, (C.parameters e).Germs) : Z.TopExists :=
  fun e => (C.parameters e).existsMatches (h e)

theorem lowerExists (h : ∀ p i (hp : Z.label i = some p),
    Nonempty (LocalMatching.LocalSolutions.{u,z} (Z.lower p i hp))) : Z.LowerExists :=
  fun p i hp => (h p i hp).elim fun G => G.existsMatches

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
