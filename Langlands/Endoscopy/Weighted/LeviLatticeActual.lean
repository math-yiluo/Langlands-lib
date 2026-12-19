import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # The Lie lattice of an integral model and a cocharacter decomposition -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u

/-- Let `G` be connected reductive over a nonarchimedean local field `F`, `M` an integral model
of `G` over `𝒪_F` with connected reductive special fibre, and `χ` a cocharacter of `M` with
generic cocharacter `λ`. Write `𝔩`, `𝔲` and `𝔲̄` for the images in `𝔤 = Lie(G)` of the Lie
algebras of the Levi `Z_G(λ)`, of `U_G(λ)` and of `U_G(λ⁻¹)` under the differentials of their
inclusions. Then the differential of `Z_G(λ) → G` is injective, `𝔤 = 𝔩 ⊕ 𝔲 ⊕ 𝔲̄`, and the Lie
lattice `𝔨` of `M` is in good position: every `y ∈ 𝔨` is `a + b + c` with `a ∈ 𝔨 ∩ 𝔩`,
`b ∈ 𝔨 ∩ 𝔲` and `c ∈ 𝔨 ∩ 𝔲̄`. -/
def LeviLatticeActualStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom],
    GroupScheme.IsConnectedReductive G →
    ∀ (M : GroupScheme.IntegralModel ↥𝒪[F] F G),
    GroupScheme.IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
      [IsAffineHom (M.cellLevi χ).X.hom]
      [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
      [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme
        (M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ))).X.hom],
    Function.Injective (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F) ∧
    IsCompl (LinearMap.range (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F).toLinearMap)
      (LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F) ⊔
        LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom
            (M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ))) F)) ∧
    Disjoint
      (LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F))
      (LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom
          (M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ))) F)) ∧
    ∀ y ∈ RationalLie.lattice M,
      ∃ a ∈ RationalLie.lattice M,
        a ∈ LinearMap.range (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F).toLinearMap ∧
      ∃ b ∈ RationalLie.lattice M,
        b ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F) ∧
      ∃ c ∈ RationalLie.lattice M,
        c ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom
            (M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ))) F) ∧
      y = a + b + c

end Langlands.Endoscopy.Weighted
