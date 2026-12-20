import Langlands.Global.Adelic
import Langlands.Global.AdelicFunctoriality.Extension
import Mathlib.FieldTheory.Galois.Basic

/-! # A uniform number-field extension for the local geometric comparison -/

open Langlands.Global
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local

universe u v w

/-- Mœglin–Waldspurger X.3.6. Prescribe finite Galois extensions at finitely many
places. Every completion above each of them must realize the given extension. -/
def UniformExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (d : ℕ)
    (S : Finset (FinitePlace F)) (T : Finset (InfinitePlace F))
    (E : S → Type v) [∀ s, Field (E s)] [∀ s, Algebra (FiniteCompletion F s.val) (E s)]
    [∀ s, FiniteDimensional (FiniteCompletion F s.val) (E s)]
    [∀ s, IsGalois (FiniteCompletion F s.val) (E s)]
    (D : T → Type w) [∀ t, Field (D t)] [∀ t, Algebra (InfiniteCompletion F t.val) (D t)]
    [∀ t, FiniteDimensional (InfiniteCompletion F t.val) (D t)]
    [∀ t, IsGalois (InfiniteCompletion F t.val) (D t)],
    (∀ s, Module.finrank (FiniteCompletion F s.val) (E s) ≤ d) →
    (∀ t, Module.finrank (InfiniteCompletion F t.val) (D t) ≤ d) →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K),
      Module.finrank F K ≤ d.factorial ∧
      (∀ (s : S) (q : FinitePlace K) [q.asIdeal.LiesOver s.val.asIdeal],
        Nonempty (FiniteCompletion K q ≃ₐ[FiniteCompletion F s.val] E s)) ∧
      (∀ (t : T) (q : InfinitePlace K) [q.LiesOver t.val],
        Nonempty (InfiniteCompletion K q ≃ₐ[InfiniteCompletion F t.val] D t))

end Langlands.Stabilization.Local
