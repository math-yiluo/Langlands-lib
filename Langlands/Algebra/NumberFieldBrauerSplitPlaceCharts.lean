import Langlands.Algebra.LocalReducedCharpolyNeighborhood
import Langlands.Algebra.NumberFieldBrauerFiniteSupport
import Langlands.FieldTheory.ClosureTransport
import Langlands.Global.Adelic

/-! # Matrix charts at split places of a number-field central simple algebra -/

noncomputable section

set_option autoImplicit false

open NumberField Langlands.CentralSimple
open scoped TensorProduct

universe u

namespace Langlands.Brauer

variable {F : Type u} [Field F] [NumberField F] (A : CSA.{u, u} F) {n : ℕ}

omit [NumberField F] in
private theorem nonempty_chart_of_isSplit (L : Type u) [Field L] [Algebra F L]
    (hn : Module.finrank F A = n ^ 2) (h : IsSplit (baseChange L A)) :
    Nonempty (L ⊗[F] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  have hm := matrix_size_eq_reducedDegree F A L m e
  rw [reducedDegree, hn, pow_two, Nat.sqrt_eq] at hm
  subst m
  exact ⟨e⟩

/-- A finite exceptional set and splitting charts of the prescribed degree
at each finite place outside it. -/
def cofiniteFiniteSplittingCharts (hn : Module.finrank F A = n ^ 2) :
    Σ bad : Finset (Langlands.Global.FinitePlace F),
      ∀ p : Langlands.Global.FinitePlace F, p ∉ bad →
        Langlands.Global.FiniteCompletion F p ⊗[F] A ≃ₐ[Langlands.Global.FiniteCompletion F p]
          Matrix (Fin n) (Fin n) (Langlands.Global.FiniteCompletion F p) := by
  classical
  refine ⟨(finite_nonsplitFinitePlaces A).toFinset, fun p hp => ?_⟩
  have hp' : p ∉ nonsplitFinitePlaces A := by
    simpa only [Set.Finite.mem_toFinset] using hp
  exact (nonempty_chart_of_isSplit A (Langlands.Global.FiniteCompletion F p) hn
    (Classical.not_not.mp hp')).some

/-- A chart of the prescribed degree at each infinite place of a totally complex field. -/
def complexPlaceSplittingChart [IsTotallyComplex F] (hn : Module.finrank F A = n ^ 2)
    (w : NumberField.InfinitePlace F) :
    w.Completion ⊗[F] A ≃ₐ[w.Completion] Matrix (Fin n) (Fin n) w.Completion := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  let : IsAlgClosed w.Completion := Langlands.FieldTheory.isAlgClosed_of_ringEquiv _ e.symm
  exact (nonempty_chart_of_isSplit A w.Completion hn
    (isSplit_of_isAlgClosed (baseChange w.Completion A))).some

end Langlands.Brauer
