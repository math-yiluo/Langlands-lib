import Langlands.Cohomology.Tate.FreeTensorCupStatement
import Langlands.Cohomology.Tate.NormZeroCocycle

/-! # Inflation of norm-zero tensor cocycles

The statement compares the norm-zero tensor cocycles of `Langlands.Tate.normZeroCochain` for a
finite group `H` and for a finite group `G` mapping onto it. The coefficients of `H` map
equivariantly to those of `G`, the lattices are identified, and the chosen degree-two cocycle of
`H` inflates to the order of the kernel times the chosen cocycle of `G`, up to a coboundary.
-/

open CategoryTheory groupCohomology
open scoped MonoidalCategory TensorProduct

universe u

namespace Langlands.Tate

/-- Let `π : G → H` be a surjection of finite groups with `|G| = n |H|`. Let `ι : A_H → A_G` and
an isomorphism `τ : D_H ≃ D_G` of integral coefficients be equivariant along `π`, with `D_G`
free of finite rank, let `a_G` represent a Tate class of `G`, and let
`ι (a_H (π g, π g')) = n • a_G (g, g') + (ρ(g) β(g') - β(g g') + β(g))` for a one-cochain `β`.
Then for every `x ∈ D_H` of norm zero, the one-cocycle `g ↦ (ι ⊗ τ) (z_H (π g))`, where `z_H` is
the norm-zero cocycle of `a_H` and `x`, differs from the norm-zero cocycle of `a_G` and `τ x` by
the coboundary of an element of `A_G ⊗ D_G`. -/
def InflateNormZeroStatement : Prop :=
  ∀ {G H : Type u} [Group G] [Group H] [Fintype G] [Fintype H] (π : G →* H),
    Function.Surjective π → ∀ n : ℕ, Fintype.card G = n * Fintype.card H →
    ∀ (AH : Rep.{u} IntegralScalar.{u} H) (AG : Rep.{u} IntegralScalar.{u} G)
      (DH : Rep.{u} IntegralScalar.{u} H) (DG : Rep.{u} IntegralScalar.{u} G),
      Module.Free IntegralScalar.{u} DG → Module.Finite IntegralScalar.{u} DG →
    ∀ (ι : AH →ₗ[IntegralScalar.{u}] AG) (τ : DH ≃ₗ[IntegralScalar.{u}] DG),
      (∀ (g : G) (a : AH), ι (AH.ρ (π g) a) = AG.ρ g (ι a)) →
      (∀ (g : G) (x : DH), τ (DH.ρ (π g) x) = DG.ρ g (τ x)) →
    ∀ (aH : cocycles₂ AH) (aG : cocycles₂ AG), IsTateClass AG (H2π AG aG) →
      (∃ β : G → AG, ∀ g g' : G, ι (aH (π g, π g')) =
        n • aG (g, g') + (AG.ρ g (β g') - β (g * g') + β g)) →
    ∀ x : DH, (∑ h : H, DH.ρ h x) = 0 →
      ∃ v : AG ⊗[IntegralScalar.{u}] DG, ∀ g : G,
        TensorProduct.map ι τ.toLinearMap (normZeroCochain AH DH aH x (π g)) -
            normZeroCochain AG DG aG (τ x) g =
          (AG ⊗ DG : Rep.{u} IntegralScalar.{u} G).ρ g v - v

end Langlands.Tate
