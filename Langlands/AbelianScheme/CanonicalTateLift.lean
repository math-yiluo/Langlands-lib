import Langlands.AbelianScheme.GeometricChevalleyTate
import Langlands.AbelianScheme.Tate.FiniteFieldPointAction

/-! # The canonical Galois-equivariant lift on geometric Tate spaces -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.CommGroupScheme

open GroupScheme.Tate.PrimeAdic

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Tate space of the group after extension from `k` to `K`. -/
abbrev geometricTateSpace (G : CommGroupScheme (Spec (.of k))) :=
  ((baseChange (Spec.algebraMap k K)).obj G).TateSpace ℓ

/-- The Tate map of a homomorphism after extension of the ground field. -/
def geometricTateMap {G H : CommGroupScheme (Spec (.of k))} (f : G ⟶ H) :
    geometricTateSpace K ℓ G →ₗ[PadicAlgCl ℓ] geometricTateSpace K ℓ H :=
  tateSpaceMap ℓ ((baseChange (Spec.algebraMap k K)).map f)

/-- Galois acts on the geometric Tate space through its action on the
`K`-points of the model `G`, fixing the coefficient field. -/
def geometricTateAction (G : CommGroupScheme (Spec (.of k))) (σ : K ≃ₐ[k] K) :
    Module.End (PadicAlgCl ℓ) (geometricTateSpace K ℓ G) :=
  (modelTateAction (G := G.toGrp) (b := Spec.algebraMap k K) (Iso.refl _) ℓ
    ((algSpec (.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op)).baseChange (PadicAlgCl ℓ)

/-- A linear section on Tate spaces commuting with every Galois automorphism. -/
def IsEquivariantTateSection {P A : CommGroupScheme (Spec (.of k))} (q : P ⟶ A)
    (s : geometricTateSpace K ℓ A →ₗ[PadicAlgCl ℓ] geometricTateSpace K ℓ P) : Prop :=
  (geometricTateMap K ℓ q).comp s = LinearMap.id ∧
    ∀ σ : K ≃ₐ[k] K,
      (geometricTateAction K ℓ P σ).comp s = s.comp (geometricTateAction K ℓ A σ)

end Langlands.CommGroupScheme

namespace Langlands.AbelianScheme

open CommGroupScheme

/-- Over a finite field an abelian quotient with affine kernel has a quasi-lift,
and every quasi-lift induces the unique equivariant Tate section upon division
by its positive multiplier. -/
def CanonicalTateLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (P : CommGroupScheme (Spec (.of k)))
    (A : AbelianScheme (Spec (.of k))) (q : P ⟶ A.toCommGroupScheme),
    Flat (CommGroupScheme.hom q) → LocallyOfFinitePresentation (CommGroupScheme.hom q) →
    Surjective (CommGroupScheme.hom q) → IsAffineHom (CommGroupScheme.kernel q).X.hom →
    (∃ (N : ℕ) (a : A.toCommGroupScheme ⟶ P), 0 < N ∧ a ≫ q = N • 𝟙 A.toCommGroupScheme) ∧
    ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
      (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
      ∀ (N : ℕ) (a : A.toCommGroupScheme ⟶ P), 0 < N → a ≫ q = N • 𝟙 A.toCommGroupScheme →
      ∀ s : geometricTateSpace K ℓ A.toCommGroupScheme →ₗ[PadicAlgCl ℓ] geometricTateSpace K ℓ P,
        IsEquivariantTateSection K ℓ q s ↔ s = (N : PadicAlgCl ℓ)⁻¹ • geometricTateMap K ℓ a

end Langlands.AbelianScheme
