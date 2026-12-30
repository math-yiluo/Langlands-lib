import Langlands.LinearAlgebra.Witt.MaslovOrbit
import Langlands.LinearAlgebra.Witt.MaslovIdentitiesStatement
import Langlands.GroupTheory.CentralCocycle
import Mathlib.Tactic.Abel

/-!
# Central cocycles from Maslov identities

Derivation of Fintzen–Kaletha, Lemmas A.3.1 and A.3.3(2) from Proposition
A.2.5. The argument uses the normalizations even when orbit points agree.
-/

noncomputable section
namespace Langlands.Witt

universe u

open Langlands.LinearMap.BilinForm (isometryGroup)
open Multiplicative (ofAdd)
attribute [local instance] Langlands.trivialCoefficientAction

variable {k : Type u} [Field k] [Invertible (2 : k)]
  {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {η : LinearMap.BilinForm k V} {L M N P : Submodule k V}
  (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)
  (hL : IsLagrangian η L) (hM : IsLagrangian η M)

include hτ ha hn in
theorem maslov_diagonal_change (hL : IsLagrangian η L) (hM : IsLagrangian η M)
    (hN : IsLagrangian η N) (hP : IsLagrangian η P) :
    maslov η L N P + maslov η L M N = maslov η M N P + maslov η L M P := by
  have he := (hτ k V η ha hn L M N hL hM hN).2.2 P hP
  apply sub_eq_zero.mp
  rw [← neg_eq_zero, ← he]
  abel

include hτ ha hn hL in
theorem relativeIndex_cocycle (g h j : isometryGroup η) :
    relativeIndex η L (g * h) j + relativeIndex η L g h =
      relativeIndex η L h j + relativeIndex η L g (h * j) := by
  have e := maslov_diagonal_change hτ ha hn hL (hL.translate g) (hL.translate (g * h))
    (hL.translate (g * h * j))
  have em : maslov η (translate g L) (translate (g * h) L) (translate (g * h * j) L) =
      relativeIndex η L h j := by
    rw [mul_assoc, translate_mul g h, translate_mul g (h * j), maslov_translate]
    rfl
  rw [em, mul_assoc] at e
  simpa only [relativeIndex, mul_assoc] using e

include hτ ha hn hL in
theorem relativeIndex_one_one : relativeIndex η L 1 1 = 0 := by
  rw [relativeIndex, one_mul, translate_one]
  exact (hτ k V η ha hn L L L hL hL hL).2.1 (.inl rfl)

/-- The normalized relative cocycle with trivial action on `QW k`. -/
def relativeCocycle (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)
    (hL : IsLagrangian η L) : CentralTwoCocycle (isometryGroup η) (Multiplicative (QW k)) where
  toFun p := ofAdd (relativeIndex η L p.1 p.2)
  cocycle g h j := congrArg ofAdd (relativeIndex_cocycle hτ ha hn hL g h j)
  normalized := congrArg ofAdd (relativeIndex_one_one hτ ha hn hL)

@[simp] theorem relativeCocycle_apply (g h : isometryGroup η) :
    relativeCocycle hτ ha hn hL (g, h) = ofAdd (relativeIndex η L g h) := rfl

/-- Pull back the relative cocycle for the diagonal along `g ↦ (1,g)`. -/
def graphCocycle (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate) :
    CentralTwoCocycle (isometryGroup η) (Multiplicative (QW k)) :=
  CentralTwoCocycle.pullback
    (relativeCocycle hτ (doubled_isAlt ha) (doubled_nondegenerate hn)
      (graph_isLagrangian hn 1)) (secondFactor η)

@[simp] theorem graphCocycle_apply (g h : isometryGroup η) :
    graphCocycle hτ ha hn (g, h) = ofAdd (graphIndex η g h) :=
  congrArg ofAdd (graphIndex_eq_relativeIndex η g h).symm

/-- The change of base Lagrangian from `M` to `L`. -/
def comparisonIndex (η : LinearMap.BilinForm k V) (L M : Submodule k V) (g : isometryGroup η) :
    QW k := maslovPolygon η L M [translate g M, translate g L]

include hτ ha hn hL hM in
theorem comparisonIndex_coboundary (g h : isometryGroup η) :
    relativeIndex η M g h + comparisonIndex η L M (g * h) =
      comparisonIndex η L M g + comparisonIndex η L M h + relativeIndex η L g h := by
  have d₁ := maslov_diagonal_change hτ ha hn hL hM (hM.translate g) (hM.translate (g * h))
  have d₂ := maslov_diagonal_change hτ ha hn hL (hL.translate g) (hM.translate g)
    (hM.translate (g * h))
  have d₃ := maslov_diagonal_change hτ ha hn hL (hL.translate g) (hM.translate (g * h))
    (hL.translate (g * h))
  have sw := (hτ k V η ha hn L (translate g M) (translate g L) hL
    (hM.translate g) (hL.translate g)).1
  rw [sw, translate_mul g h, maslov_translate] at d₂
  rw [translate_mul g h, translate_mul g h L, maslov_translate] at d₃
  rw [translate_mul g h] at d₁
  simp only [relativeIndex, comparisonIndex, maslovPolygon_four, translate_mul g h]
  rw [← add_assoc, ← d₁]
  have e := congrArg₂ (· + ·) d₂ d₃
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr e]
  abel

omit [Invertible (2 : k)] [FiniteDimensional k V] in
theorem IsLagrangian.doubled_prod (hL : IsLagrangian η L) (hM : IsLagrangian η M) :
    IsLagrangian (doubled η) (L.prod M) := by
  apply le_antisymm
  · intro x hx
    constructor
    · change x.1 ∈ L
      rw [← show L.orthogonalBilin η = L from hL]
      intro y hy
      simpa [doubled] using hx (y, 0) ⟨hy, M.zero_mem⟩
    · change x.2 ∈ M
      rw [← show M.orthogonalBilin η = M from hM]
      intro y hy
      simpa [doubled] using hx (0, y) ⟨L.zero_mem, hy⟩
  · intro x hx y hy
    change -η y.1 x.1 + η y.2 x.2 = 0
    rw [hL.pair_eq_zero hy.1 hx.1, hM.pair_eq_zero hy.2 hx.2, neg_zero, zero_add]

omit [Invertible (2 : k)] [FiniteDimensional k V] in
theorem translate_secondFactor (g : isometryGroup η) (L M : Submodule k V) :
    translate (secondFactor η g) (L.prod M) = L.prod (translate g M) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.1, y.2, hy.2, rfl⟩
  · rintro ⟨hx, y, hy, he⟩
    exact ⟨(x.1, y), ⟨hx, hy⟩, Prod.ext rfl he⟩

/-- The four-vertex cochain of Lemma A.8.6(1), from graph to relative indices. -/
def graphComparison (η : LinearMap.BilinForm k V) (L : Submodule k V)
    (g : isometryGroup η) : QW k :=
  maslovPolygon (doubled η) (L.prod L) (graph (1 : isometryGroup η))
    [graph g, L.prod (translate g L)]

theorem graphComparison_eq (η : LinearMap.BilinForm k V) (L : Submodule k V)
    (g : isometryGroup η) :
    comparisonIndex (doubled η) (L.prod L) (graph (1 : isometryGroup η)) (secondFactor η g) =
      graphComparison η L g := by
  rw [comparisonIndex, translate_graph, mul_one, translate_secondFactor]
  rfl

include hτ ha hn hL in
theorem graphComparison_coboundary (g h : isometryGroup η) :
    graphIndex η g h + graphComparison η L (g * h) =
      graphComparison η L g + graphComparison η L h + relativeIndex η L g h := by
  have e := comparisonIndex_coboundary hτ (doubled_isAlt ha) (doubled_nondegenerate hn)
    (hL.doubled_prod hL) (graph_isLagrangian hn 1) (secondFactor η g) (secondFactor η h)
  have hzero : maslov (-η) L L L = 0 :=
    (maslov_swap η L L L ha).symm.trans ((hτ k V η ha hn L L L hL hL hL).2.1 (.inl rfl))
  have er : relativeIndex (doubled η) (L.prod L) (secondFactor η g) (secondFactor η h) =
      relativeIndex η L g h := by
    rw [relativeIndex, ← map_mul, translate_secondFactor, translate_secondFactor, doubled,
      maslov_prod, hzero, zero_add]
    rfl
  rw [← graphIndex_eq_relativeIndex, er, ← map_mul, graphComparison_eq, graphComparison_eq,
    graphComparison_eq] at e
  exact e

end Langlands.Witt
