import Langlands.AbelianScheme.ChevalleyRankSemicontinuity

/-! # Well-defined geometric Chevalley ranks and local constancy of their sum -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Chevalley ranks of the geometric fibres exist, are independent of
all choices over a point, and have locally constant sum. -/
def ChevalleyRanksWellDefinedStatement : Prop :=
  ∀ (S : Scheme.{u}) (P : CommGroupScheme S), Smooth P.X.hom →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S),
      ∃ a t : ℕ, HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t) ∧
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
      (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (s' : Spec (CommRingCat.of Ω') ⟶ S)
      (a t a' t' : ℕ), Set.range s = Set.range s' →
      HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t →
      HasChevalleyRanks ((CommGroupScheme.baseChange s').obj P) a' t' → a = a' ∧ t = t') ∧
    ∀ x : S, ∃ (U : S.Opens) (d : ℕ), x ∈ U ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
        (a t : ℕ), (∃ y ∈ Set.range s, y ∈ U) →
        HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t → t + a = d

end Langlands.AbelianScheme
