import Langlands.AbelianScheme.Basic

/-! # A finite field of definition for a map to an abelian variety -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A homomorphism from a smooth geometrically connected commutative
algebraic group to an abelian variety over an algebraic extension of a
finite field descends together with its source and target. -/
def FiniteFieldQuotientModelStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K]
    (P : CommGroupScheme (Spec (.of K))) [Smooth P.X.hom] [GeometricallyConnected P.X.hom]
    (A : AbelianScheme (Spec (.of K))) (q : P ⟶ A.toCommGroupScheme),
  ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : Algebra L K)
    (P₀ : CommGroupScheme (Spec (.of L))) (_ : Smooth P₀.X.hom)
    (_ : GeometricallyConnected P₀.X.hom) (A₀ : AbelianScheme (Spec (.of L)))
    (q₀ : P₀ ⟶ A₀.toCommGroupScheme),
    let B := CommGroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap L K)))
    ∃ (i : P ≅ B.obj P₀) (j : A.toCommGroupScheme ≅ B.obj A₀.toCommGroupScheme),
      i.hom ≫ B.map q₀ = q ≫ j.hom

end Langlands.AbelianScheme
