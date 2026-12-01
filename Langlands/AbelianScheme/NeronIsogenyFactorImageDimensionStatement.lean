import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Mathlib.Topology.KrullDimension

/-! # The dimension of the special image of an isogeny-factor endomorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Langlands.GroupScheme

namespace Langlands.AbelianScheme

/-- Let `W` be a discrete valuation ring with fraction field `L`, let `A` and `J` be abelian
varieties over `L`, with `A` smooth of relative dimension `d`, and let `f : J ⟶ A` and
`i : A ⟶ J` be homomorphisms with `i ≫ f = n • 𝟙 A` for some `n > 0`. Let `N` be a Néron model
of `J` over `W` and `ε` the endomorphism of `N` extending `f ≫ i`. Let `Ω` be an algebraically
closed field with a homomorphism `τ` from the residue field of `W`, and let `G` be a relative
identity component of the base change of `N` to the geometric point `Spec Ω → Spec W`; suppose
that `G` is an extension of an abelian variety by a split torus, and let `ε₀` be the
restriction of `ε` to `G`. Then the image of `ε₀`, as a subspace of the underlying space of
`G`, has topological Krull dimension at least `d`. -/
def NeronIsogenyFactorImageDimensionStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A J : AbelianScheme (Spec (.of L))) (f : J ⟶ A) (i : A ⟶ J) (n : ℕ),
    0 < n → i ≫ f = n • 𝟙 A →
    ∀ (d : ℕ), SmoothOfRelativeDimension d A.X.hom →
    ∀ (N : NeronModel W L J) (ε : N.group ⟶ N.group),
      AbelianScheme.commHom (f ≫ i) ≫ N.genericIso.hom =
        N.genericIso.hom ≫
          (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map ε →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (τ : ResidueField W →+* Ω)
      (G : CommGroupScheme (Spec (.of Ω)))
      (j : G ⟶ (CommGroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ) ≫
        Spec.algebraMap W (ResidueField W))).obj N.group),
      IsRelativeIdentityComponent _ (CommGroupScheme.groupHom j) →
      Nonempty (SplitSemiabelianPresentation G) →
    ∀ (ε₀ : G ⟶ G),
      ε₀ ≫ j = j ≫ (CommGroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ) ≫
        Spec.algebraMap W (ResidueField W))).map ε →
      (d : WithBot ℕ∞) ≤
        topologicalKrullDim (Set.range (CommGroupScheme.groupHom ε₀).hom.hom.left.base)

end Langlands.AbelianScheme
