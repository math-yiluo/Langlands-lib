import Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof
import Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic

/-! # The toric part of the fixed Tate module lies in the augmentation submodule -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- The inclusion of the toric part in Grothendieck's orthogonality theorem, free of duality
and pinned to the specialization of the fixed part. Let `W` be a strictly Henselian discrete
valuation ring with fraction field `L`, let `A` be an abelian variety over `L` with Néron
model `N` over `W`, and let `ℓ` be a prime invertible in `W`. Let `t` be a monomorphism from
a split torus to the geometric special fibre of `N`. At every geometric point of `Spec L`,
write `V` for the subspace of the rational `ℓ`-adic Tate module of `A` fixed by the finite
étale fundamental group, and `sp : V ≃ V_ℓ(N₀)` for its identification with the rational
Tate module of the geometric special fibre (restriction of integral points of the Néron
model, inverted, followed by reduction). Then for every vector `w` of the rational Tate
module of the torus, `sp⁻¹ (V_ℓ(t) w)` lies in the span of the images of `g - 1` over the
elements `g` of the fundamental group. -/
def StrictHenselianToricKernelAugmentationStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W)) (μ : ℕ)
    (t : GroupScheme.splitTorus.commGroupScheme
        (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ)) ⟶
      N.geometricSpecialFibre),
    Mono (CommGroupScheme.hom t) →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
      (w : GroupScheme.Tate.PrimeAdic.Rational
        (GroupScheme.splitTorus.commGroupScheme
          (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ))).toGrp
        (Over.mk (𝟙 _)) ℓ),
      ((((N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ)).symm
          (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
            (CommGroupScheme.groupHom t) w) : Tate.PrimeAdic.Rational A (Over.mk s) ℓ)) ∈
        ⨆ g : FundamentalGroup s (geometricFiberFinite s),
          LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
            (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)


/-- The inclusion of `StrictHenselianToricKernelAugmentationStatement` for a split torus in a
relative identity component `J` of the geometric special fibre, pinned to the specialization
isomorphism `NeronModel.inertiaInvariantTateEquiv` from the fixed part to the rational Tate
module of `J`. -/
theorem StrictHenselianToricKernelAugmentationStatement.identityComponent
    (h : StrictHenselianToricKernelAugmentationStatement.{u})
    (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W))
    (J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    (μ : ℕ)
    (t : GroupScheme.splitTorus.commGroupScheme
        (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ)) ⟶ J)
    (ht : Mono (CommGroupScheme.hom t))
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
    (w : GroupScheme.Tate.PrimeAdic.Rational
      (GroupScheme.splitTorus.commGroupScheme
        (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ))).toGrp
      (Over.mk (𝟙 _)) ℓ) :
    (((N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).symm
        (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
          (CommGroupScheme.groupHom t) w) :
        Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu) :
        Tate.PrimeAdic.Rational A (Over.mk s) ℓ) ∈
      ⨆ g : FundamentalGroup s (geometricFiberFinite s),
        LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
          (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1) := by
  have : IsOpenImmersion (CommGroupScheme.hom i) := hi.isOpenImmersion
  have hti : Mono (CommGroupScheme.hom (t ≫ i)) := by
    rw [CommGroupScheme.hom_comp]
    infer_instance
  have key : (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).symm
      (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
        (CommGroupScheme.groupHom t) w) =
      ((N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ)).symm
        (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
          (CommGroupScheme.groupHom (t ≫ i)) w) := by
    rw [NeronModel.inertiaInvariantTateEquiv, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_symm, NeronModel.identityComponentTateEquiv_apply]
    congr 1
    change _ = GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom t ≫ CommGroupScheme.groupHom i) w
    rw [GroupScheme.Tate.PrimeAdic.rationalMap_comp, LinearMap.comp_apply,
      GroupScheme.Tate.PrimeAdic.rationalMap_eq_rationalPointMap _ _ (CommGroupScheme.groupHom i)]
  rw [key]
  exact h W L A N ℓ hℓ μ (t ≫ i) hti Ω s hu w

end Langlands.AbelianScheme
