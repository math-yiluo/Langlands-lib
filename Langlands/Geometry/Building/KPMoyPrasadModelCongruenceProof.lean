import Langlands.Geometry.Building.KPMoyPrasadModelStatements
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadDescent
import Langlands.GroupScheme.Dilatation.CongruenceModelBaseChangeProof

/-! # Proof: the congruence subgroups of the models `𝒢_{x,r}` over the integers of `F`

This module proves `MoyPrasadModelCongruenceStatement` (KP Proposition 8.5.16 for the models
over `𝒪[F]` of KP §9.8.2; Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023)). The
`n`-th congruence subgroup of a model `M` over `𝒪[F]` is the group of integral points of its
congruence model; these are the `G(F)`-points of the integral points over the integers of `K`
of the congruence model of the base change of `M`. The statement over the integers of `K` is
`unramifiedMoyPrasadCongruence`, and `comap_minimalCongruentMoyPrasad_eq` identifies the
`G(F)`-points of `G(K)_{x,r+n}` with `P_{x,r+n}`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance moyPrasadModelCongruenceAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

local instance moyPrasadModelCongruenceIntegerAlgebra {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance moyPrasadModelCongruenceIntegerScalarTower {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- **KP Proposition 8.5.16 for the descended models.** The `n`-th congruence subgroup of a
smooth model over `𝒪[F]` with integral points `G(K)_{x,r}` over the integers of `K` is
`P_{x,r+n}`. -/
theorem moyPrasadModelCongruence : MoyPrasadModelCongruenceStatement.{u} := by
  intro F _ _ _ _ G _ P hP h t L x r M hM hpts n
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hcong := unramifiedMoyPrasadCongruence F (baseChanged F (UnramifiedClosure F) G)
    L.buildingData L.centralizer_isTorus (L.e x) r M.baseChangeUnramified
    (M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM) hpts n
  rw [← M.integralPoints_congruenceModel hϖ n,
    (M.congruenceModel hϖ (n : ℕ)).integralPoints_eq_comap_baseChangeUnramified,
    M.baseChangeUnramified_congruenceModel_integralPoints hϖ n, hcong]
  exact L.comap_minimalCongruentMoyPrasad_eq hP h x _

end Langlands.Geometry.Building
