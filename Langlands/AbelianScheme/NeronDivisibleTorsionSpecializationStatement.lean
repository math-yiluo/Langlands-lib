import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed

/-! # Torsion of a semiabelian special fibre and the special fibre of an isogeny factor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- Let `W` be a discrete valuation ring with fraction field `L`, let `A` and `J` be abelian
varieties over `L` with homomorphisms `f : J ⟶ A` and `i : A ⟶ J`, let `N` be a Néron model of `A`
over `W`, and let `ℓ` be a prime invertible in `W`. Let `L'` be an extension of `L` and `W'` a
strictly Henselian discrete valuation ring with fraction field `L'` and a local homomorphism `W →
W'` compatible with `W → L → L'`. Suppose that every family `a 0, a 1, …` of `L'`-valued points of
`A` with `a 0` killed by a power of `ℓ` and `a (r + 1) ^ ℓ = a r` (the group law of `A` written
multiplicatively) consists of restrictions of `L`-valued points. Let `N'` be a Néron model over `W'`
of the base change `J_{L'}`, and `ε` the endomorphism of `N'` extending the base change of `f ≫ i`.
Let `k̄` be the algebraic closure of the residue field `k` of `W`, let `τ` be an embedding over `k`
of the residue field of `W'` into `k̄`, and let `G'` be a relative identity component of the base
change of `N'` to the resulting geometric point `Spec k̄ → Spec W'`, an extension of an abelian
variety by a split torus, on which `ε` restricts to `ε₀`. Then for every relative identity component
`G` of the geometric special fibre of `N` there is a homomorphism `ψ : G ⟶ G'` such that for every
`k̄`-point `x` of `G'` of `ℓ`-power order, `ε₀ x` is the image under `ψ` of a `k̄`-point of `G`. -/
def NeronDivisibleTorsionSpecializationStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime],
    IsUnit (ℓ : W) →
    ∀ (J : AbelianScheme (Spec (.of L))) (f : J ⟶ A) (i : A ⟶ J)
      (L' : Type u) [Field L'] [Algebra L L']
      (W' : Type u) [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
      [HenselianLocalRing W'] [IsSepClosed (ResidueField W')]
      [Algebra W W'] [IsLocalHom (algebraMap W W')] [Algebra W' L'] [IsFractionRing W' L']
      [Algebra W L'] [IsScalarTower W W' L'] [IsScalarTower W L L'],
    (∀ (a : ℕ → (Over.mk (Spec.algebraMap L L') ⟶ A.toGrp.X)) (ν : ℕ),
      a 0 ^ (ℓ ^ ν) = 1 → (∀ r, a (r + 1) ^ ℓ = a r) →
      ∀ r, ∃ b : Over.mk (𝟙 (Spec (.of L))) ⟶ A.toGrp.X,
        Over.homMk (U := Over.mk (Spec.algebraMap L L')) (V := Over.mk (𝟙 (Spec (.of L))))
          (Spec.algebraMap L L') (Category.comp_id _) ≫ b = a r) →
    ∀ (N' : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj J))
      (ε : N'.group ⟶ N'.group),
      AbelianScheme.commHom ((baseChange (Spec.algebraMap L L')).map (f ≫ i)) ≫
          N'.genericIso.hom =
        N'.genericIso.hom ≫
          (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W' L')).map ε →
    ∀ (τ : ResidueField W' →+* AlgebraicClosure (ResidueField W)),
      τ.comp (ResidueField.map (algebraMap W W')) =
        algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W)) →
    ∀ (G' : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
      (j' : G' ⟶ (CommGroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ) ≫
        Spec.algebraMap W' (ResidueField W'))).obj N'.group),
      IsRelativeIdentityComponent _ (CommGroupScheme.groupHom j') →
      Nonempty (SplitSemiabelianPresentation G') →
    ∀ (ε₀ : G' ⟶ G'),
      ε₀ ≫ j' = j' ≫ (CommGroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ) ≫
        Spec.algebraMap W' (ResidueField W'))).map ε →
    ∀ (G : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
      (j : G ⟶ N.geometricSpecialFibre),
      IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp (CommGroupScheme.groupHom j) →
      ∃ ψ : G ⟶ G',
        ∀ (x : Over.mk (𝟙 (Spec (.of (AlgebraicClosure (ResidueField W))))) ⟶ G'.toGrp.X)
          (m : ℕ), x ^ (ℓ ^ m) = 1 →
          ∃ y : Over.mk (𝟙 (Spec (.of (AlgebraicClosure (ResidueField W))))) ⟶ G.toGrp.X,
            y ≫ (CommGroupScheme.groupHom ψ).hom.hom =
              x ≫ (CommGroupScheme.groupHom ε₀).hom.hom

end Langlands.AbelianScheme
