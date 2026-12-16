import Langlands.AbelianScheme.CommutativeChevalleyStatement

/-! # The dimensions of a geometric Chevalley decomposition -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The quotient and kernel conditions of `CommutativeChevalleyStatement` on a
geometric fibre. The kernel is the scheme-theoretic kernel. -/
def IsGeometricChevalleyQuotient {k : Type u} [Field k] [IsAlgClosed k]
    (G : CommGroupScheme (Spec (CommRingCat.of k)))
    (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme) : Prop :=
  Smooth (CommGroupScheme.hom q) ∧ Surjective (CommGroupScheme.hom q) ∧
    Smooth (CommGroupScheme.kernel q).X.hom ∧ IsAffineHom (CommGroupScheme.kernel q).X.hom ∧
    ConnectedSpace (CommGroupScheme.kernel q).X.left

/-- The dimension of the smooth connected affine part of a geometric fibre,
expressed without choosing a quotient. -/
def HasAffineDimension {k : Type u} [Field k] [IsAlgClosed k]
    (G : CommGroupScheme (Spec (CommRingCat.of k))) (δ : ℕ) : Prop :=
  ∃ (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme),
    IsGeometricChevalleyQuotient G A q ∧
      SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom

/-- Existence of an affine dimension and additivity for each Chevalley quotient.
The dimension of the quotient map is the dimension of the kernel. -/
def ChevalleyDimensionFormulaStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    (d : ℕ), SmoothOfRelativeDimension d G.X.hom → QuasiCompact G.X.hom →
    ConnectedSpace G.X.left →
    (∃ δ : ℕ, HasAffineDimension G δ) ∧
    ∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A q →
      ∃ δ a : ℕ, SmoothOfRelativeDimension δ (CommGroupScheme.hom q) ∧
        SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom ∧
        A.HasRelativeDimension a ∧ d = δ + a

end Langlands.AbelianScheme
