import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Dynamic.BaseChange
import Langlands.GroupScheme.Torus.Relative

/-! # Cocharacters of a torus over the integers of a local field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.GroupScheme.IntegralModel

/-- **Cocharacters of integral tori.** Let `F` be a nonarchimedean local field with ring of
integers `𝒪`, and let `M` be an integral model over `𝒪` of a group scheme `T` over `F` whose
group `M.group` is a torus over `𝒪` (it splits on an étale cover of `Spec 𝒪`). Then every
cocharacter `μ : 𝔾_m → T` over `F` is the generic fibre, through the identification
`M.genericIso` of the generic fibre of `M.group` with `T`, of a cocharacter
`χ : 𝔾_m → M.group` over `𝒪`. -/
def TorusModelCocharacterStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : GroupScheme (Spec (CommRingCat.of F))) (M : LocalFieldIntegralModel F T),
    RelativeTorus.IsTorus M.group →
    ∀ μ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T,
      ∃ χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group,
        Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ ≫ M.genericIso.hom = μ

end Langlands.GroupScheme.IntegralModel
