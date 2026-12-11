import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.Global.FiniteCompletionLocalField
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Totally real cyclic globalization with finite étale prescriptions
-/

namespace Langlands.BaseChange.Unitary

open Langlands.BaseChange Langlands.Global Langlands.TraceFormula
open NumberField (IsTotallyReal)
open scoped NumberField TensorProduct

local instance (k : Type) [Field k] [NumberField k] (v : FinitePlace k) :
    CharZero (FiniteCompletion k v) :=
  charZero_of_injective_algebraMap (algebraMap k (FiniteCompletion k v)).injective

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

/-- Unramified étale coordinates with the canonical valuation on the completion. -/
abbrev FiniteCompletionUnramifiedEtaleCoordinates (k : Type) [Field k] [NumberField k]
    (v : FinitePlace k) :=
  UnramifiedEtaleCoordinates.{0, 0} (FiniteCompletion k v)

/-- Degree of the splitting field of the `2^r`-th cyclotomic polynomial. -/
noncomputable abbrev TwoPowerCyclotomicDegree (K : Type) [Field K] (r : ℕ) : ℕ :=
  Module.finrank K (Polynomial.cyclotomic (2 ^ r) K).SplittingField

/-- If the exceptional dyadic set is nonempty, it has an unprescribed member.
The relevant level is the first cyclotomic degree four, when that level divides `l`
as a power of two. -/
def HasFreeGrunwaldWangPlace (k : Type) [Field k] [NumberField k]
    (S : Finset (FinitePlace k)) (l : ℕ) : Prop :=
  ∀ r : ℕ, 3 ≤ r → 2 ^ r ∣ l → TwoPowerCyclotomicDegree k r = 4 →
    (∀ j < r, TwoPowerCyclotomicDegree k j ≤ 2) →
    (∃ v : FinitePlace k, (2 : 𝓞 k) ∈ v.asIdeal ∧
      TwoPowerCyclotomicDegree (FiniteCompletion k v) r = 4) →
    ∃ v : FinitePlace k, v ∉ S ∧ (2 : 𝓞 k) ∈ v.asIdeal ∧
      TwoPowerCyclotomicDegree (FiniteCompletion k v) r = 4

/-- A finite collection of unramified cyclic étale algebras with chosen generators
over a totally real field globalizes to a cyclic field of the prescribed degree,
split at infinity, under the free-place condition. -/
def TotallyRealCyclicEtaleGlobalizationStatement : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k]
    (S : Finset (FinitePlace k)) (l : ℕ) (_ : 0 < l)
    (P : ∀ v : S, FiniteCompletionUnramifiedEtaleCoordinates k v.val)
    (σ : ∀ v : S, (P v).L ≃ₐ[FiniteCompletion k v.val] (P v).L),
    (∀ v : S, IsCyclicAlgebra (σ v) l) →
    HasFreeGrunwaldWangPlace k S l →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L)
      (_ : FiniteDimensional k L) (g : L ≃ₐ[k] L),
      IsCyclicAlgebra g l ∧
      (∀ w : InfinitePlace k, IsCyclicShiftSplit k L w.Completion g l) ∧
      ∀ v : S,
        (∃ e : (P v).L ≃ₐ[FiniteCompletion k v.val] (FiniteCompletion k v.val ⊗[k] L),
          ∀ x, e (σ v x) = Algebra.TensorProduct.congr
            (AlgEquiv.refl : FiniteCompletion k v.val ≃ₐ[k] FiniteCompletion k v.val) g (e x)) ∧
        (IsField (P v).L → IsUnramifiedFieldAt k L v.val l)

end Langlands.BaseChange.Unitary
