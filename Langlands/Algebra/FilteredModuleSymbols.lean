import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.End

/-! # Symbols of linear maps on an increasing module filtration -/

open scoped DirectSum

set_option autoImplicit false

namespace Langlands.Algebra.FilteredModule

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The subspace below a grade, taken to be zero below degree zero. -/
def previous (F : ℕ → Submodule k V) : ℕ → Submodule k V
  | 0 => ⊥
  | n + 1 => F n

/-- The quotient of one filtration piece by the preceding piece. -/
abbrev Piece (F : ℕ → Submodule k V) (n : ℕ) :=
  F n ⧸ (previous F n).comap (F n).subtype

/-- The associated graded module of a filtration indexed by the natural numbers. -/
abbrev Graded (F : ℕ → Submodule k V) := ⨁ n, Piece F n

/-- The map from a filtration piece to its associated graded summand. -/
def of (F : ℕ → Submodule k V) (n : ℕ) : F n →ₗ[k] Graded F :=
  (DirectSum.lof k ℕ (Piece F) n).comp ((previous F n).comap (F n).subtype).mkQ

theorem of_eq_zero (F : ℕ → Submodule k V) {n : ℕ} (v : F n) :
    of F n v = 0 ↔ (v : V) ∈ previous F n := by
  change of F n v = 0 ↔ v ∈ (previous F n).comap (F n).subtype
  rw [← Submodule.Quotient.mk_eq_zero (p := (previous F n).comap (F n).subtype)
    (x := v)]
  constructor
  · intro h
    have h' := congrArg (DirectSum.component k ℕ (Piece F) n) h
    simpa [of, Submodule.mkQ_apply] using h'
  · intro h
    simp [of, Submodule.mkQ_apply, h]

theorem linearMap_ext (F : ℕ → Submodule k V)
    {N : Type*} [AddCommGroup N] [Module k N] {f g : Graded F →ₗ[k] N}
    (h : ∀ n (v : F n), f (of F n v) = g (of F n v)) : f = g := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro q
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective ((previous F n).comap (F n).subtype) q
  exact h n v

variable (F : ℕ → Submodule k V)

private theorem mem_previous_of_mem (hF : Monotone F) {m n : ℕ} (hmn : m < n)
    {v : V} (hv : v ∈ F m) : v ∈ previous F n := by
  cases n with
  | zero => omega
  | succ n => exact hF (Nat.le_of_lt_succ hmn) hv

private theorem symbol_previous (hF : Monotone F) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (f : Module.End k V) (hf : ∀ n v, v ∈ F n → f v ∈ F (σ n))
    (n : ℕ) {v : V} (hv : v ∈ previous F n) : f v ∈ previous F (σ n) := by
  cases n with
  | zero =>
    change v ∈ (⊥ : Submodule k V) at hv
    have hzero : v = 0 := by simpa using hv
    simp [hzero]
  | succ n => exact mem_previous_of_mem F hF (hσ (Nat.lt_succ_self n)) (hf n v hv)

/-- A filtered linear map induces a map on associated graded pieces when
its index map is strictly increasing. -/
def symbol (hF : Monotone F) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (f : Module.End k V) (hf : ∀ n v, v ∈ F n → f v ∈ F (σ n)) :
    Module.End k (Graded F) :=
  DirectSum.toModule k ℕ _ fun n ↦
    (DirectSum.lof k ℕ (Piece F) (σ n)).comp
      (((previous F n).comap (F n).subtype).mapQ
        ((previous F (σ n)).comap (F (σ n)).subtype)
        (f.restrict (hf n))
        (fun _ hv ↦ symbol_previous F hF hσ f hf n hv))

@[simp]
theorem symbol_of (hF : Monotone F) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (f : Module.End k V) (hf : ∀ n v, v ∈ F n → f v ∈ F (σ n))
    (n : ℕ) (v : F n) :
    symbol F hF σ hσ f hf (of F n v) = of F (σ n) ⟨f v, hf n v v.property⟩ := by
  simp only [symbol, of, LinearMap.comp_apply, DirectSum.toModule_lof]
  rfl

private theorem strictMono_succ : StrictMono Nat.succ :=
  fun _ _ h ↦ Nat.succ_lt_succ h

/-- The degree-one symbol of an operator raising the filtration by one. -/
def succSymbol (hF : Monotone F) (f : Module.End k V)
    (hf : ∀ n v, v ∈ F n → f v ∈ F (n + 1)) : Module.End k (Graded F) :=
  symbol F hF Nat.succ strictMono_succ f hf

@[simp]
theorem succSymbol_of (hF : Monotone F) (f : Module.End k V)
    (hf : ∀ n v, v ∈ F n → f v ∈ F (n + 1)) (n : ℕ) (v : F n) :
    succSymbol F hF f hf (of F n v) = of F (n + 1) ⟨f v, hf n v v.property⟩ :=
  symbol_of F hF Nat.succ strictMono_succ f hf n v

/-- Two degree-one symbols commute when the commutator of the underlying
maps raises the filtration index by at most one. -/
theorem commute_succ_symbols (hF : Monotone F) (f g : Module.End k V)
    (hf : ∀ n v, v ∈ F n → f v ∈ F (n + 1))
    (hg : ∀ n v, v ∈ F n → g v ∈ F (n + 1))
    (hcomm : ∀ n v, v ∈ F n → f (g v) - g (f v) ∈ F (n + 1)) :
    Commute (succSymbol F hF f hf) (succSymbol F hF g hg) := by
  unfold Commute SemiconjBy
  apply linearMap_ext F (N := Graded F)
  intro n v
  simp only [Module.End.mul_apply, succSymbol_of]
  rw [← sub_eq_zero, ← map_sub (of F (n + 1 + 1)), of_eq_zero]
  exact hcomm n v v.property

end Langlands.Algebra.FilteredModule
