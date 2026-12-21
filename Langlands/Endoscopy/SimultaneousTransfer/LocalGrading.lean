import Langlands.Endoscopy.SimultaneousTransfer.SourcePatching
import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram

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

/-- The ambient parameter restricted along the twisted Levi embedding. -/
def SourceLevi.parameter {X M : SourceSpace F} (L : SourceLevi X M)
    (C : OrbitParameter X.α T) : OrbitParameter M.α T where
  value := C.value ∘ L.L.chart.j
  continuous := C.continuous.comp L.L.chart.continuous_j
  invariant := by
    intro g p
    simp only [Function.comp_apply, ← L.L.chart.conj_i, C.invariant]

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F} (A : Z.Grading) (C : OrbitParameter Z.X.α T)

/-- Other representatives of the same degree, and all higher Levis. -/
def Grading.off (p : Z.Proper) : Set Z.Proper :=
  {r | A.degree p < A.degree r ∨ r ∈ A.reps ∧ A.degree r = A.degree p ∧ r ≠ p}

/-- Local orbital extensions for one cuspidal piece at a time. -/
def Grading.SourceGerms : Prop :=
  ∀ p ∈ A.reps, ∀ a : A.cusp p, ∀ t : T,
    ∃ V : Set T, t ∈ V ∧ IsOpen V ∧ ∃ x : Z.X.tests.Q,
      (∀ q : (Z.sourceLevi p).L.regular,
        C.value ((Z.sourceLevi p).L.ambient q).val ∈ V →
        Z.X.tests.eval ((Z.sourceLevi p).L.ambient q) x = (Z.M p).tests.eval q.val a.val) ∧
      ∀ r ∈ A.off p, ∀ q : (Z.sourceLevi r).L.regular,
        C.value ((Z.sourceLevi r).L.ambient q).val ∈ V →
        Z.X.tests.eval ((Z.sourceLevi r).L.ambient q) x = 0

variable [ZeroDimensionalSpace T] [CharZero F] (laws : DescentLaws.{u})

theorem Grading.liftOne (localSol : A.SourceGerms C) (p : Z.Proper) (hp : p ∈ A.reps)
    (a : A.cusp p) : ∃ x : Z.X.tests.Q, (Z.sourceLevi p).constant laws x = a.val ∧
      ∀ r ∈ A.off p, (Z.sourceLevi r).constant laws x = 0 := by
  let I := (Z.sourceLevi p).L.regular ⊕ (Σ r : A.off p, (Z.sourceLevi r.val).L.regular)
  let point : I → Regular Z.X.α := Sum.elim (Z.sourceLevi p).L.ambient
    (fun rq => (Z.sourceLevi rq.1.val).L.ambient rq.2)
  let b : I → ℂ := Sum.elim (fun q => (Z.M p).tests.eval q.val a.val) (fun _ => 0)
  have bound : ∃ K : Set T, IsCompact K ∧ ∀ i, b i ≠ 0 → C.value (point i).val ∈ K := by
    obtain ⟨K, compact, h⟩ := ((Z.sourceLevi p).parameter C).support (Z.M p).d a.val
    refine ⟨K, compact, ?_⟩
    rintro (q | rq) ne
    · exact h q.val ne
    · exact (ne rfl).elim
  have germs : ∀ t : T, ∃ V : Set T, t ∈ V ∧ IsOpen V ∧ ∃ x : Z.X.tests.Q,
      ∀ i, C.value (point i).val ∈ V → Z.X.tests.eval (point i) x = b i := by
    intro t
    obtain ⟨V, ht, ho, x, onP, offP⟩ := localSol p hp a t
    refine ⟨V, ht, ho, x, ?_⟩
    rintro (q | ⟨r, q⟩)
    · exact onP q
    · exact offP r.val r.property q
  obtain ⟨x, hx⟩ := C.glue Z.X.d point b bound germs
  refine ⟨x, ?_, ?_⟩
  · apply SourceRestriction.eq_of_eval (L := (Z.sourceLevi p).L) (Z.M p).d laws.separation
    intro q
    exact ((Z.sourceLevi p).eval laws q x).trans (hx (.inl q))
  · intro r hr
    apply SourceRestriction.eq_of_eval (L := (Z.sourceLevi r).L) (Z.M r).d laws.separation
    intro q
    rw [map_zero]
    exact ((Z.sourceLevi r).eval laws q x).trans (hx (.inr ⟨⟨r, hr⟩, q⟩))

/-- Assemble the simultaneous source lift in a given degree. -/
theorem Grading.lift (localSol : A.SourceGerms C) (finite : A.reps.Finite)
    (n : ℕ) (a : ∀ p : {p // p ∈ A.reps ∧ A.degree p = n}, A.cusp p.val) :
    ∃ x : Z.X.tests.Q, (∀ r, n+1 ≤ A.degree r → (Z.sourceLevi r).constant laws x = 0) ∧
      ∀ p : {p // p ∈ A.reps ∧ A.degree p = n}, (Z.sourceLevi p.val).constant laws x = (a p).val := by
  classical
  let P := {p // p ∈ A.reps ∧ A.degree p = n}
  have hf : Finite P := (finite.subset (fun _ h => h.1)).to_subtype
  let _ := Fintype.ofFinite P
  choose x hx hz using fun p : P => A.liftOne C laws localSol p.val p.property.1 (a p)
  refine ⟨∑ p : P, x p, ?_, ?_⟩
  · intro r hr
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro p _
    apply hz p r
    exact Or.inl (lt_of_eq_of_lt p.property.2 hr)
  · intro p
    rw [map_sum, Finset.sum_eq_single p]
    · exact hx p
    · intro r _ ne
      exact hz r p.val (Or.inr ⟨p.property.1, p.property.2.trans r.property.2.symm,
        fun h => ne (Subtype.ext h.symm)⟩)
    · simp

/-- Geometric conditions on representatives and the test for membership in
    the Weyl-invariant cuspidal submodule. -/
structure Grading.SourceGeometry : Prop where
  finite : A.reps.Finite
  coherent : Z.X.D.Coherent
  cover : ∀ r, ∀ q : (Z.sourceLevi r).L.regular, ∃ p ∈ A.reps, A.degree p = A.degree r ∧
    ∃ (s : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
      (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient s).val =
        ((Z.sourceLevi r).L.ambient q).val
  cusp : ∀ p ∈ A.reps, ∀ a : (Z.M p).tests.Q,
    (∀ (q : (Z.sourceLevi p).L.regular) r, A.degree p < A.degree r →
      ∀ (s : (Z.sourceLevi r).L.regular) (g : rationalPoints Z.X.G),
        (rationalTwist Z.X.α).conj g ((Z.sourceLevi r).L.ambient s).val =
          ((Z.sourceLevi p).L.ambient q).val → (Z.M p).tests.eval q.val a = 0) →
    (∀ (q s : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
        (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient s).val =
          ((Z.sourceLevi p).L.ambient q).val →
        (Z.M p).tests.eval q.val a = ((Z.X.D.ω g)⁻¹ : ℂˣ).val * (Z.M p).tests.eval s.val a) →
    a ∈ A.cusp p

theorem Grading.sourceGrading (R : RowLaws.{u}) (geo : A.SourceGeometry)
    (localSol : A.SourceGerms C) (low : Z.LowerExists) :
    (Z.layers R.toDescentLaws A low).SourceGrading := by
  let d := R.toDescentLaws
  have compare (x : Z.X.tests.Q) (p r : Z.Proper) (q : (Z.sourceLevi p).L.regular)
      (s : (Z.sourceLevi r).L.regular) (g : rationalPoints Z.X.G)
      (hg : (rationalTwist Z.X.α).conj g ((Z.sourceLevi r).L.ambient s).val =
        ((Z.sourceLevi p).L.ambient q).val) :
      (Z.M p).tests.eval q.val ((Z.sourceLevi p).constant d x) =
        ((Z.X.D.ω g)⁻¹ : ℂˣ).val * (Z.M r).tests.eval s.val ((Z.sourceLevi r).constant d x) := by
    rw [(Z.sourceLevi p).eval, (Z.sourceLevi r).eval]
    exact Source.eval_conj geo.coherent Z.X.d R.conjugacy orbitalCharacter _ _ g hg x
  refine ⟨?_, ?_, A.lift C d localSol geo.finite⟩
  · intro n x h p
    apply geo.cusp p.val p.property.1
    · intro q r hr s g hg
      have hz : (Z.sourceLevi r).constant d x = 0 :=
        h r (lt_of_eq_of_lt p.property.2.symm hr)
      exact (compare x p.val r q s g hg).trans (by rw [hz, map_zero, mul_zero])
    · exact compare x p.val p.val
  · intro n x h hz r hr
    rcases hr.eq_or_lt with he | he
    · apply SourceRestriction.eq_of_eval (L := (Z.sourceLevi r).L) (Z.M r).d d.separation
      intro q
      obtain ⟨p, hp, deg, s, g, hg⟩ := geo.cover r q
      have zero : (Z.sourceLevi p).constant d x = 0 := hz ⟨p, hp, deg.trans he.symm⟩
      exact (compare x r p q s g hg).trans (by
        rw [zero, map_zero, mul_zero]
        exact (map_zero ((Z.M r).tests.eval q.val)).symm)
    · exact h r he

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
