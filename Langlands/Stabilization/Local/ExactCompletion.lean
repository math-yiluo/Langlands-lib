import Mathlib.FieldTheory.Galois.GaloisClosure
import Langlands.Stabilization.Local.DecompositionBase

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.ExactCompletion

universe u v

/-- Realize a prescribed local Galois extension and the action of its
Galois group over the decomposition field of an enlarged splitting field. -/
def Statement : Prop :=
  ∀ {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (p : FinitePlace F) (E : FiniteGaloisIntermediateField F Ω)
    (S : Type v) [Field S] [Algebra (FiniteCompletion F p) S]
    [FiniteDimensional (FiniteCompletion F p) S] [IsGalois (FiniteCompletion F p) S],
    ∃ N : FiniteGaloisIntermediateField F Ω, E ≤ N ∧
      letI := NumberField.of_module_finite F N
      ∀ w : FinitePlacesAbove N p,
      let K := decompositionField p w.val
      ∃ t : FinitePlacesAbove K p, w.val.asIdeal.LiesOver t.val.asIdeal ∧
        Subsingleton (FinitePlacesAbove N t.val) ∧
        ∃ (b : FiniteCompletion K t.val ≃ₐ[FiniteCompletion F p] FiniteCompletion F p)
          (ι : S →ₐ[FiniteCompletion F p] FiniteCompletion N w.val)
          (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Algebra L N)
          (_ : IsScalarTower K L N) (_ : IsGalois K L) (q : FinitePlacesAbove L t.val),
          w.val.asIdeal.LiesOver q.val.asIdeal ∧ Subsingleton (FinitePlacesAbove L t.val) ∧
          Module.finrank K L = Module.finrank (FiniteCompletion F p) S ∧
          (∀ x : N, x ∈ Set.range (algebraMap L N) ↔
            algebraMap N (FiniteCompletion N w.val) x ∈ Set.range ι) ∧
          ∃ (e : FiniteCompletion L q.val ≃+* S)
            (π : (L ≃ₐ[K] L) ≃* (S ≃ₐ[FiniteCompletion F p] S)),
            (∀ a : FiniteCompletion K t.val, e (algebraMap _ _ a) = algebraMap _ S (b a)) ∧
            (∀ x : L, ι (e (algebraMap L _ x)) =
              algebraMap N (FiniteCompletion N w.val) (algebraMap L N x)) ∧
            ∀ g x, π g (e (algebraMap L _ x)) = e (algebraMap L _ (g x))

end Langlands.Stabilization.Local.ExactCompletion
