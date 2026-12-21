import Langlands.Endoscopy.SimultaneousTransfer.LieInduction
import Langlands.Endoscopy.SimultaneousTransfer.LocalGrading

noncomputable section
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.Grading

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Z : LocalFamily.{u,w} F} (A : Z.Grading)
  {T : Type z} [TopologicalSpace T] (C : OrbitParameter Z.X.α T) (p : Z.Proper)

/-- Common regular rows on the distinguished proper Levi and the Levis
where a zero constant term is required. -/
abbrev SourceIndex := (Z.sourceLevi p).L.regular ⊕ (Σ r : A.off p, (Z.sourceLevi r.val).L.regular)

def point : A.SourceIndex p → Regular Z.X.α := Sum.elim (Z.sourceLevi p).L.ambient
  (fun rq => (Z.sourceLevi rq.1.val).L.ambient rq.2)

def prescribed (a : A.cusp p) : A.SourceIndex p → ℂ :=
  Sum.elim (fun q => (Z.M p).tests.eval q.val a.val) (fun _ => 0)

/-- Descent comparisons near a semisimple parameter. Rows in `silent`
include the ones of strictly higher local split-center dimension. -/
structure SourceNeighborhood (t : T) where
  L : LieInduction.{u,w} F
  down : A.cusp p →ₗ[ℂ] (∀ i, (L.B i).Q)
  weyl : ∀ a i, down a i ∈ (L.weyl i).action.invariants
  invariant : ∀ a, down a ∈ L.outer.invariants
  up : L.action.invariants → Z.X.tests.Q
  silent : Set (A.SourceIndex p)
  seen : L.I → Set (A.SourceIndex p)
  cover : ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s → j ∈ silent ∨ ∃ i, j ∈ seen i
  invisible : ∀ j ∈ silent, ∀ f, Z.X.tests.eval (A.point p j) (up f) = 0
  zero : ∀ j ∈ silent, ∀ a, A.prescribed p a j = 0
  index : ∀ i, seen i → (L.B i).Index
  scale : ∀ i, seen i → ℂ
  ambient : ∀ i (j : seen i) f, Z.X.tests.eval (A.point p j.val) (up f) =
    scale i j * (L.B i).eval (index i j) (L.terms f.val i)
  levi : ∀ i (j : seen i) a, A.prescribed p a j.val =
    scale i j * (L.B i).eval (index i j) (down a i)
  converges : ∀ i, ∀ S ∈ (L.weyl i).near, ∀ᶠ s in 𝓝 t,
    ∀ j : seen i, C.value (A.point p j.val).val = s → index i j ∈ S

variable {A C p} {t : T}

/-- One lift works on all regular rows above a neighborhood of the parameter. -/
theorem SourceNeighborhood.lift (U : A.SourceNeighborhood C p t) (a : A.cusp p) :
    ∃ x : Z.X.tests.Q, ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s →
      Z.X.tests.eval (A.point p j) x = A.prescribed p a j := by
  obtain ⟨f, hf, h⟩ := U.L.invariant (U.down a) (U.weyl a) (U.invariant a)
  have agree (i : U.L.I) : ∀ᶠ k in (U.L.weyl i).near,
      (U.L.B i).eval k (U.L.terms f i) = (U.L.B i).eval k (U.down a i) := by
    have hz : (U.L.weyl i).germ (U.L.terms f i - U.down a i) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (h i)
    filter_upwards [((U.L.weyl i).germ_zero _).mp hz] with k hk
    rw [map_sub] at hk
    exact sub_eq_zero.mp hk
  refine ⟨U.up ⟨f, hf⟩, ?_⟩
  filter_upwards [U.cover, eventually_all.mpr (fun i => U.converges i _ (agree i))] with s hs he
  intro j hj
  rcases hs j hj with h₀ | ⟨i, hi⟩
  · rw [U.invisible j h₀, U.zero j h₀]
  · let k : U.seen i := ⟨j, hi⟩
    exact (U.ambient i k ⟨f, hf⟩).trans
      ((congrArg (U.scale i k * ·) (he i k hj)).trans (U.levi i k a).symm)

variable (A C)

/-- At parameters with locally zero Levi evaluations, no chart is needed. -/
def SourceDescent : Prop := ∀ p ∈ A.reps, ∀ t : T,
  (∀ a : A.cusp p, ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s → A.prescribed p a j = 0) ∨
    Nonempty (A.SourceNeighborhood C p t)

theorem germs_of_descent (D : A.SourceDescent C) : A.SourceGerms C := by
  intro p hp a t
  have ex : ∃ x : Z.X.tests.Q, ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s →
      Z.X.tests.eval (A.point p j) x = A.prescribed p a j := by
    rcases D p hp t with h | h
    · exact ⟨0, (h a).mono fun s hs j hj => (map_zero _).trans (hs j hj).symm⟩
    · obtain ⟨U⟩ := h
      exact U.lift a
  obtain ⟨x, hx⟩ := ex
  obtain ⟨V, hV, ho, ht⟩ := mem_nhds_iff.mp hx
  refine ⟨V, ht, ho, x, fun q hq => ?_, fun r hr q hq => ?_⟩
  · exact hV hq (.inl q) rfl
  · exact hV hq (.inr ⟨⟨r, hr⟩, q⟩) rfl

theorem sourceGradingOfDescent [CharZero F] [ZeroDimensionalSpace T] (R : RowLaws.{u})
    (geo : A.SourceGeometry) (D : A.SourceDescent C) (low : Z.LowerExists) :
    (Z.layers R.toDescentLaws A low).SourceGrading :=
  A.sourceGrading C R geo (A.germs_of_descent C D) low

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.Grading
