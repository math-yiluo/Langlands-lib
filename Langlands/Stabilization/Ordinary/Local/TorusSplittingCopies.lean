import Langlands.Stabilization.Ordinary.Local.FullPlaceCopies
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Compatible full places for a global torus splitting model -/

open AlgebraicGeometry Langlands.GroupScheme
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A splitting model with the prescribed Galois group and any number
of compatible copies of the local extension, including one spare place. -/
def TorusSplittingCopiesStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (n : ℕ), IsTorus T.toGrp →
    IsSplitTorus ((CommGroupScheme.baseChange
      (algebraBaseMap F (P.w.1.adicCompletion E))).obj T).toGrp →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K)
      (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
      (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
      IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
      Module.finrank K L = Module.finrank F E ∧
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp ∧
      (∃ e : (L ≃ₐ[K] L) ≃* (E ≃ₐ[F] E),
        ∀ g x, algebraMap E L (e g x) = g (algebraMap E L x)) ∧
      ∃ Q : Fin (n + 1) → FullCompletion K L,
        Function.Injective (fun i => (Q i).v) ∧
        (∀ i, P.IsCopy (Q i)) ∧
        ∀ i j, ∃ f : (Q i).w.1.adicCompletion L ≃+* (Q j).w.1.adicCompletion L,
          (Q i).Compatible (Q j) f ∧
          ∀ x : E, f (algebraMap L ((Q i).w.1.adicCompletion L) (algebraMap E L x)) =
            algebraMap L ((Q j).w.1.adicCompletion L) (algebraMap E L x)

end Langlands.Stabilization.Ordinary.Local
