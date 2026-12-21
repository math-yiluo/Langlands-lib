import Langlands.Endoscopy.SimultaneousTransfer.RegularForward
import Langlands.Endoscopy.SimultaneousTransfer.CompositeRows
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRelations
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Mathlib.RepresentationTheory.Invariants

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {A : LocalMatching X Y}

/-- Stable descent into local spaces with a finite action. Each local comparison
uses standard and nonstandard matching followed by summation over source pieces. -/
structure ForwardDescent where
  I : Type v
  [finite : Finite I]
  B : I → Tests.{u,u}
  L : ∀ i, Matching.SumData.{u,u,v} X.tests (B i)
  descent : ∀ i, (L i).Descent
  H : Type v
  [group : Group H]
  [card : Fintype H]
  action : Representation ℂ H (∀ i, (B i).Q)
  down : Y.tests.Q →ₗ[ℂ] (∀ i, (B i).Q)
  lifts : action.invariants ≤ LinearMap.range down

attribute [instance] ForwardDescent.finite ForwardDescent.group ForwardDescent.card

namespace ForwardDescent
variable (D : ForwardDescent.{u,v} (X := X) (Y := Y))

/-- The translated evaluations of one row on the local product. -/
structure Expansion where
  i : D.H → D.I
  j : ∀ h, (D.L (i h)).rows.regular
  c : D.H → ℂˣ

namespace Expansion
variable {D} (E : D.Expansion)

def value (h : D.H) : (∀ i, (D.B i).Q) →ₗ[ℂ] ℂ :=
  (E.c h : ℂ) • (((D.B (E.i h)).eval (E.j h).val).comp (LinearMap.proj (E.i h)))

/-- Ambient coefficients after averaging the translated evaluations. -/
def coeff : Regular X.α →₀ ℂ :=
  (Fintype.card D.H : ℂ)⁻¹ • ∑ h, (E.c h : ℂ) • (D.L (E.i h)).rows.coeff (E.j h)

/-- The row comparison uses only the target descent, the finite action and
formal coefficients on the source. -/
structure Compares (p : A.N.rows Y.E) : Prop where
  stable : ∀ y, Y.tests.eval p.val y = E.value 1 (D.down y)
  translate : ∀ h x, E.value 1 (D.action h x) = E.value h x
  factors : X.D.orbitClass E.coeff = X.D.orbitClass (A.rows.coeff p)

variable [CharZero F]

theorem evaluate {p : A.N.rows Y.E} (hp : E.Compares p) (f : X.tests.Test)
    (x : ∀ i, (D.B i).Q)
    (hx : ∀ i (j : (D.L i).rows.regular), (D.B i).eval j.val (x i) = (D.L i).rows.row j f)
    [Invertible (Fintype.card D.H : ℂ)] (y : Y.tests.Q) (hy : D.down y = D.action.averageMap x) :
    Y.tests.eval p.val y = A.rows.row p f := by
  have hm := Source.orbital_of_orbitClass_eq A.measures.source X.d hp.factors
  have hrow : Finsupp.linearCombination ℂ X.tests.orbital E.coeff f = A.rows.row p f :=
    DFunLike.congr_fun hm f
  have avg : D.action.averageMap x = ⅟(Fintype.card D.H : ℂ) • ∑ h, D.action h x := by
    simp [Representation.averageMap, GroupAlgebra.average, map_sum]
  rw [hp.stable, hy, avg, map_smul, map_sum, ← hrow, coeff, map_smul, map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply, invOf_eq_inv]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hp.translate, value, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    hx, map_smul, LinearMap.smul_apply]
  rfl

end Expansion

/-- Coverage can be restricted to a neighborhood in the common parameter space. -/
def Covers {T : Type z} [TopologicalSpace T] (C : A.Parameters T) (a : T) : Prop :=
  ∀ᶠ t in 𝓝 a, ∀ p : A.N.rows Y.E, C.value p = t → ∃ E : D.Expansion, E.Compares p

variable [CharZero F] {T : Type z} [TopologicalSpace T]

theorem solve {C : A.Parameters T} {a : T} (cov : D.Covers C a) (f : X.tests.Test) :
    ∃ V : Set T, a ∈ V ∧ IsOpen V ∧ ∃ g : Y.tests.Test,
      ∀ p : A.N.rows Y.E, C.value p ∈ V → Y.tests.orbital p.val g = A.rows.row p f := by
  obtain ⟨V, hV, ho, ha⟩ := mem_nhds_iff.mp cov
  choose g hg using fun i => (D.L i).existsMatches (D.descent i) f
  let x : ∀ i, (D.B i).Q := fun i => (D.B i).classOf (g i)
  let : Invertible (Fintype.card D.H : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  obtain ⟨y, hy⟩ := D.lifts (D.action.averageMap_invariant x)
  obtain ⟨b, rfl⟩ := Y.tests.kernel.mkQ_surjective y
  refine ⟨V, ha, ho, b, fun p hp => ?_⟩
  obtain ⟨E, hE⟩ := hV hp p rfl
  exact E.evaluate hE f x hg (Y.tests.classOf b) hy

end ForwardDescent

namespace Parameters
variable [CharZero F] {T : Type z} [TopologicalSpace T] (C : A.Parameters T)

/-- Regular interpolation by sections or a compact family, or compatible descent. -/
def Covered : Prop := ∀ a : T, Nonempty (C.RegularCover.{u,v,z} a) ∨
  Nonempty (C.CompactCover a) ∨ ∃ D : ForwardDescent.{u,v} (X := X) (Y := Y), D.Covers C a

theorem germs_of_covered (h : C.Covered.{u,v,z})
    (loc : StableLocalStatement.{u}) : C.Germs := by
  intro f a
  rcases h a with hr | hc | ⟨D, hd⟩
  · exact hr.elim fun U => U.solve matchingCovariance matchingSum loc f
  · exact hc.elim fun U => U.solve matchingCovariance matchingSum loc f
  · exact D.solve hd f

/-- Data for clopen patching, including for proper Levi occurrences. -/
def solutions [ZeroDimensionalSpace T] (h : C.Covered.{u,v,z})
    (loc : StableLocalStatement.{u}) : A.LocalSolutions.{u,z} where
  T := T
  chart := C
  germs := C.germs_of_covered h loc

end Parameters
end Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
