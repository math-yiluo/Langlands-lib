import Langlands.Geometry.Perverse.MixedExceptionalFiber
import Langlands.Geometry.Perverse.ProjectiveCoordinates

/-! # Mixed duals over a dense open of the projective base -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Compatibility of local mixedness with open immersions and the generic
mixedness of a dual on relative projective space. -/
def ProjectiveMixedDualStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ),
    (∀ (U X : Scheme.{u}) [U.Over (Spec (.of k))] [X.Over (Spec (.of k))]
      [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]
      [IsSeparated (U ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
      [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
      (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k))] (x : U),
      (∀ K : WeilComplex k ℓ X, WeilMixedNear ι (j x) K ↔
        WeilMixedNear ι x ((WeilComplex.upperStar j).obj K)) ∧
      ∀ L : WeilComplex k ℓ U,
        WeilMixedNear ι (j x) (weilDual ((WeilComplex.derivedLowerShriek k ℓ j).obj L)) ↔
          WeilMixedNear ι x (weilDual L)) ∧
    ∀ (S : Scheme.{u}) [S.Over (Spec (.of k))] [AlgebraicGeometry.IsIntegral S]
      [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
      [IsSeparated (S ↘ Spec (.of k))] (N : Type u) [Finite N],
      letI : LocallyOfFiniteType (ℙ(N; S) ↘ Spec (.of k)) :=
        inferInstanceAs (LocallyOfFiniteType (ℙ(N; S) ↘ S ≫ S ↘ Spec (.of k)))
      letI : QuasiCompact (ℙ(N; S) ↘ Spec (.of k)) :=
        inferInstanceAs (QuasiCompact (ℙ(N; S) ↘ S ≫ S ↘ Spec (.of k)))
      letI : IsSeparated (ℙ(N; S) ↘ Spec (.of k)) :=
        inferInstanceAs (IsSeparated (ℙ(N; S) ↘ S ≫ S ↘ Spec (.of k)))
      ∀ K : WeilComplex k ℓ ℙ(N; S), WeilMixed ι K →
        ∃ V : S.Opens, genericPoint S ∈ V ∧ ∀ x : ℙ(N; S),
          (ℙ(N; S) ↘ S) x ∈ V → WeilMixedNear ι x (weilDual K)

end Langlands.Geometry.Perverse
