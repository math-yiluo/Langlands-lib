import Langlands.Stabilization.Ordinary.Local.FullCompletion

/-! # Replicating a full completion by split base change -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A prolongation of both places that preserves both completed fields. -/
def FullCompletion.IsCopy {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
    [NumberField F] [NumberField E] [NumberField K] [NumberField L]
    [Algebra F E] [Algebra K L] [Algebra F K] [Algebra E L]
    (P : FullCompletion F E) (Q : FullCompletion K L) : Prop :=
  ∃ (_ : Q.v.asIdeal.LiesOver P.v.asIdeal) (_ : Q.w.1.asIdeal.LiesOver P.w.1.asIdeal),
    Function.Bijective (FiniteExtension.completionMap P.v Q.v) ∧
    Function.Bijective (FiniteExtension.completionMap P.w.1 Q.w.1)

/-- A full place has arbitrarily many mutually compatible copies, with a
further full place kept aside, after base change of the given extension. -/
def FullPlaceCopiesStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E) (n : ℕ),
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K)
      (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
      (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
      IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
      Module.finrank K L = Module.finrank F E ∧
      ∃ Q : Fin (n + 1) → FullCompletion K L,
        Function.Injective (fun i => (Q i).v) ∧
        (∀ i, P.IsCopy (Q i)) ∧
        ∀ i j, ∃ f : (Q i).w.1.adicCompletion L ≃+* (Q j).w.1.adicCompletion L,
          (Q i).Compatible (Q j) f ∧
          ∀ x : E, f (algebraMap L ((Q i).w.1.adicCompletion L) (algebraMap E L x)) =
            algebraMap L ((Q j).w.1.adicCompletion L) (algebraMap E L x)

end Langlands.Stabilization.Ordinary.Local
