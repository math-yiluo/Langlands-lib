import Langlands.AlgebraicGeometry.EquivariantNormalization
import Langlands.AlgebraicGeometry.RadicialStratification

/-!
# Geometric points of normalization spaces

The geometric-point comparison preceding Ngô Proposition 5.2.1, including
the case of the ordinary normalization space on p. 91.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry

/-- On every geometric fibre, the objects are ordinary curve normalizations.
On equivariant objects every isomorphism over the target respects the actions.
The forgetful maps of the two kinds of universal families biject geometric points. -/
def NormalizationGeometricPointsStatement : Prop :=
  ∀ (Y A : Scheme.{u}) (y : Y ⟶ A),
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a)) →
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A),
      Nonempty (NormalizationFamily y a) ∧
      ∀ M : NormalizationFamily y a, IsCurveNormalization M.ξ) ∧
    (∀ (B : Scheme.{u}) (p : B ⟶ A) (N : NormalizationFamily y p),
      N.IsUniversal → BijectiveOnGeometricPoints p) ∧
    (∀ (W : Type v) [Group W] [Finite W] (ρ : W →* Aut (Over.mk y)),
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A),
        Nonempty (EquivariantNormalizationFamily ρ a) ∧
        ∀ (M N : EquivariantNormalizationFamily ρ a) (e : M.family.Z ≅ N.family.Z),
          e.hom ≫ N.family.ξ = M.family.ξ →
          ∀ w : W, (M.action w).asIso.hom.left ≫ e.hom = e.hom ≫ (N.action w).asIso.hom.left) ∧
      (∀ (E : Scheme.{u}) (p : E ⟶ A) (N : EquivariantNormalizationFamily ρ p),
        N.IsUniversal → BijectiveOnGeometricPoints p))

end Langlands.AlgebraicGeometry
