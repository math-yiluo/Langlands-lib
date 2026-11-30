import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Separable

/-! # A finite-kernel map from the special identity component of an isogeny factor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Langlands.GroupScheme
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- Let `W` be a strictly Henselian discrete valuation ring with fraction field `L`, let `A` be
an abelian variety over `L` with Néron model `N` over `W`, and let `ℓ` be a prime invertible in
`W` such that, at every geometric point of `Spec L`, every element of the finite étale
fundamental group of `Spec L` acts unipotently on the rational `ℓ`-adic Tate module of `A`.
Let `J` be an abelian variety over `L` with homomorphisms `f : J ⟶ A` and `i : A ⟶ J` such
that `f ∘ i` is multiplication by a positive integer `n` on `A`. Let `L'` be a finite
separable extension of `L` and `W'` a discrete valuation ring with fraction field `L'` and a
local homomorphism `W → W'` compatible with `W → L → L'`. If the base change of `J` to `L'`
has a Néron model over `W'` whose geometric special identity component is an extension of an
abelian variety by a split torus, then the geometric special identity component of `N` has a
homomorphism of finite kernel to a commutative group over the same algebraically closed field
that is an extension of an abelian variety by a split torus. -/
def StrictHenselianIsogenyFactorFiniteKernelStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime],
    IsUnit (ℓ : W) →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
        (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
        (g : FundamentalGroup s (geometricFiberFinite s)),
        IsNilpotent ((Tate.PrimeAdic.rationalMonodromyRepresentation s
          (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) →
    ∀ (J : AbelianScheme (Spec (.of L))) (f : J ⟶ A) (i : A ⟶ J) (n : ℕ),
      0 < n → i ≫ f = n • 𝟙 A →
    ∀ (L' : Type u) [Field L'] [Algebra L L'] [Module.Finite L L'] [Algebra.IsSeparable L L']
      (W' : Type u) [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
      [Algebra W W'] [IsLocalHom (algebraMap W W')] [Algebra W' L'] [IsFractionRing W' L']
      [Algebra W L'] [IsScalarTower W W' L'] [IsScalarTower W L L']
      (N' : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj J)),
      N'.HasGeometricSemiabelianReduction →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W)))))
      (j : G ⟶ N.geometricSpecialFibre),
      IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp (CommGroupScheme.groupHom j) →
      ∃ (G' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W)))))
        (φ : G ⟶ G'),
        Nonempty (SplitSemiabelianPresentation G') ∧
          IsFinite (CommGroupScheme.kernel φ).X.hom

end Langlands.AbelianScheme
