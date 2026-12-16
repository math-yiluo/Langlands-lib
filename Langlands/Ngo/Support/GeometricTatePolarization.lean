import Langlands.AbelianScheme.GeometricChevalleyTate
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Polarization on a geometric Tate space -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Support

open CommGroupScheme AbelianScheme

/-- The radical condition of §7.1.4 at one geometric point, using the image
of the Tate space of the affine kernel. -/
def IsTatePolarizationAt {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {G : CommGroupScheme (Spec (CommRingCat.of k))}
    (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme)
    (ω : LinearMap.BilinForm (PadicAlgCl ℓ) (G.TateSpace ℓ)) : Prop :=
  ω.IsAlt ∧ LinearMap.ker ω = LinearMap.range (tateSpaceMap ℓ (CommGroupScheme.kernelι q))

/-- A polarization induces a unique perfect alternating pairing on the abelian
quotient and conversely. The condition is independent of the quotient. -/
def GeometricTatePolarizationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of k))) (d : ℕ),
      SmoothOfRelativeDimension d G.X.hom → ConnectedSpace G.X.left →
    ∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (a : ℕ), A.HasRelativeDimension a →
    ∀ (q : G ⟶ A.toCommGroupScheme), IsGeometricChevalleyQuotient G A q →
    ∀ ω : LinearMap.BilinForm (PadicAlgCl ℓ) (G.TateSpace ℓ),
      (IsTatePolarizationAt ℓ A q ω ↔
        ∃! b : LinearMap.BilinForm (PadicAlgCl ℓ) (A.toCommGroupScheme.TateSpace ℓ),
          b.IsAlt ∧ b.Nondegenerate ∧
            ∀ x y, b (tateSpaceMap ℓ q x) (tateSpaceMap ℓ q y) = ω x y) ∧
      ∀ (B : AbelianScheme (Spec (CommRingCat.of k))) (r : G ⟶ B.toCommGroupScheme),
        IsGeometricChevalleyQuotient G B r →
        (IsTatePolarizationAt ℓ A q ω ↔ IsTatePolarizationAt ℓ B r ω)

end Langlands.Ngo.Support
