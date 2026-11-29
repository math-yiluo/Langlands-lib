import Langlands.GroupScheme.Dynamic.SemidirectDecomposition
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Base change of the represented dynamic semidirect product -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Dynamic

variable {S S' : Scheme.{u}} (b : S' ⟶ S)
  {G : GroupScheme S} {χ : (Gm S).toGrp ⟶ G}
  {P Z U : GroupScheme S} {iP : P ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}

/-- Pulling back a representative of `P(χ)` represents the new dynamic parabolic. -/
theorem isRepresentedBy_parabolic_baseChange (hP : (parabolic χ).IsRepresentedBy iP) :
    (parabolic (baseChangeCocharacter b χ)).IsRepresentedBy
      ((GroupScheme.baseChange b).map iP) := by
  rw [parabolic_baseChange]
  exact hP.baseChange b

/-- Pulling back a representative of `U(χ)` represents the new identity-limit subgroup. -/
theorem isRepresentedBy_unipotent_baseChange (hU : (unipotent χ).IsRepresentedBy iU) :
    (unipotent (baseChangeCocharacter b χ)).IsRepresentedBy
      ((GroupScheme.baseChange b).map iU) := by
  rw [unipotent_baseChange]
  exact hU.baseChange b

variable (hP : (parabolic χ).IsRepresentedBy iP) (hZ : (centralizer χ).IsRepresentedBy iZ)
  (hU : (unipotent χ).IsRepresentedBy iU)

/-- The Levi inclusion of the pulled-back representatives is the pulled-back inclusion. -/
theorem centralizerToParabolic_baseChange :
    (GroupScheme.baseChange b).map (centralizerToParabolic hP hZ) =
      centralizerToParabolic (isRepresentedBy_parabolic_baseChange b hP)
        (isRepresentedBy_centralizer_baseChange b χ hZ) := by
  apply (isRepresentedBy_parabolic_baseChange b hP).hom_ext
  rw [← Functor.map_comp, centralizerToParabolic_comp, centralizerToParabolic_comp]

/-- The multiplication is compatible with the canonical product comparison for pullback. -/
theorem multiplication_baseChange :
    Functor.LaxMonoidal.μ (Over.pullback b) U.X Z.X ≫
        (Over.pullback b).map (multiplication hP hZ hU) =
      multiplication (isRepresentedBy_parabolic_baseChange b hP)
        (isRepresentedBy_centralizer_baseChange b χ hZ)
        (isRepresentedBy_unipotent_baseChange b hU) := by
  let hPb := isRepresentedBy_parabolic_baseChange b hP
  let hZb := isRepresentedBy_centralizer_baseChange b χ hZ
  let hUb := isRepresentedBy_unipotent_baseChange b hU
  let B := GroupScheme.baseChange b
  let F := Over.pullback b
  have hOriginal : multiplication hP hZ hU ≫ iP.hom.hom = subgroupMultiplication iU iZ :=
    multiplication_comp hP hZ hU
  have hPullback : multiplication hPb hZb hUb ≫ (B.map iP).hom.hom =
      subgroupMultiplication (B.map iU) (B.map iZ) :=
    multiplication_comp hPb hZb hUb
  apply hPb.1.right_cancellation
  change (Functor.LaxMonoidal.μ F U.X Z.X ≫ F.map (multiplication hP hZ hU)) ≫
      F.map iP.hom.hom = multiplication hPb hZb hUb ≫ (B.map iP).hom.hom
  rw [Category.assoc, ← F.map_comp, hOriginal, hPullback]
  exact RelativeLevi.subgroupMultiplication_baseChange b iU iZ

local instance (b : S' ⟶ S) (G : GroupScheme S) [IsSeparated G.X.hom] :
    IsSeparated ((GroupScheme.baseChange b).obj G).X.hom := by
  change IsSeparated (Limits.pullback.snd G.X.hom b)
  infer_instance

variable [IsSeparated G.X.hom]

/-- The represented limit homomorphism is preserved by arbitrary base change. -/
theorem limitGroupHom_baseChange :
    (GroupScheme.baseChange b).map (limitGroupHom hP hZ) =
      limitGroupHom (isRepresentedBy_parabolic_baseChange b hP)
        (isRepresentedBy_centralizer_baseChange b χ hZ) := by
  apply (isRepresentedBy_centralizer_baseChange b χ hZ).hom_ext
  rw [← Functor.map_comp]
  refine hom_ext_points fun T x => ?_
  let hPb := isRepresentedBy_parabolic_baseChange b hP
  let hZb := isRepresentedBy_centralizer_baseChange b χ hZ
  change x ≫ ((GroupScheme.baseChange b).map (limitGroupHom hP hZ ≫ iZ)).hom.hom =
    (x ≫ (limitGroupHom hPb hZb).hom.hom) ≫ ((GroupScheme.baseChange b).map iZ).hom.hom
  rw [limitGroupHom_comp]
  symm
  apply limit_eq
  apply (hasLimit_baseChange_iff b χ _ _).mpr
  change HasLimit χ
    (baseChangePointsEquiv b G T (x ≫ ((GroupScheme.baseChange b).map iP).hom.hom))
    (baseChangePointsEquiv b G T
      (x ≫ ((GroupScheme.baseChange b).map (limitGroupHom hP hZ ≫ iZ)).hom.hom))
  rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_comp, grp_comp_hom_hom,
    ← Category.assoc, limitGroupHom_comp]
  exact hasLimit_limit χ (hP.pointsEquiv _ (baseChangePointsEquiv b P T x))

/-- The inclusion of the represented identity-limit subgroup through the kernel
of the limit homomorphism commutes with base change. -/
theorem unipotentIsoKernel_inclusion_baseChange :
    let hPb := isRepresentedBy_parabolic_baseChange b hP
    let hZb := isRepresentedBy_centralizer_baseChange b χ hZ
    let hUb := isRepresentedBy_unipotent_baseChange b hU
    (GroupScheme.baseChange b).map
        ((unipotentIsoKernel (hP := hP) (hZ := hZ) hU).hom ≫ kernelι (limitGroupHom hP hZ)) =
      (unipotentIsoKernel (hP := hPb) (hZ := hZb) hUb).hom ≫ kernelι (limitGroupHom hPb hZb) := by
  dsimp only
  apply (isRepresentedBy_parabolic_baseChange b hP).hom_ext
  rw [← Functor.map_comp, Category.assoc, unipotentIsoKernel_hom_comp,
    Category.assoc, unipotentIsoKernel_hom_comp]

/-- The semidirect product of the pulled-back factors is the pullback of the original
semidirect product, as a group scheme. -/
def semidirectProductBaseChangeIso :
    (centralizerAdjointAction (isRepresentedBy_centralizer_baseChange b χ hZ)
      (isRepresentedBy_unipotent_baseChange b hU)).semidirectProduct ≅
        (GroupScheme.baseChange b).obj (centralizerAdjointAction hZ hU).semidirectProduct :=
  semidirectProductIso (isRepresentedBy_parabolic_baseChange b hP)
      (isRepresentedBy_centralizer_baseChange b χ hZ)
      (isRepresentedBy_unipotent_baseChange b hU) ≪≫
    ((GroupScheme.baseChange b).mapIso (semidirectProductIso hP hZ hU)).symm

/-- The group scheme comparison commutes with semidirect multiplication. -/
theorem semidirectProductBaseChangeIso_hom_comp :
    (semidirectProductBaseChangeIso b hP hZ hU).hom ≫
        (GroupScheme.baseChange b).map (semidirectProductIso hP hZ hU).hom =
      (semidirectProductIso (isRepresentedBy_parabolic_baseChange b hP)
        (isRepresentedBy_centralizer_baseChange b χ hZ)
        (isRepresentedBy_unipotent_baseChange b hU)).hom := by
  let f := (GroupScheme.baseChange b).mapIso (semidirectProductIso hP hZ hU)
  let g := semidirectProductIso (isRepresentedBy_parabolic_baseChange b hP)
    (isRepresentedBy_centralizer_baseChange b χ hZ) (isRepresentedBy_unipotent_baseChange b hU)
  change (g.hom ≫ f.inv) ≫ f.hom = g.hom
  simp only [Category.assoc, f.inv_hom_id, Category.comp_id]

/-- The underlying morphism of the group comparison is the canonical product comparison. -/
theorem semidirectProductBaseChangeIso_hom :
    (semidirectProductBaseChangeIso b hP hZ hU).hom.hom.hom =
      Functor.LaxMonoidal.μ (Over.pullback b) U.X Z.X := by
  let hPb := isRepresentedBy_parabolic_baseChange b hP
  let hZb := isRepresentedBy_centralizer_baseChange b χ hZ
  let hUb := isRepresentedBy_unipotent_baseChange b hU
  let F := Grp.forget (Over S')
  let f := (GroupScheme.baseChange b).mapIso (semidirectProductIso hP hZ hU)
  let g := semidirectProductIso hPb hZb hUb
  apply (cancel_mono (F.mapIso f).hom).mp
  change (F.map (g.hom ≫ f.inv)) ≫ F.map f.hom =
    Functor.LaxMonoidal.μ (Over.pullback b) U.X Z.X ≫ F.map f.hom
  rw [F.map_comp, Category.assoc, ← F.map_comp, f.inv_hom_id, F.map_id, Category.comp_id]
  change (semidirectProductIso hPb hZb hUb).hom.hom.hom =
    Functor.LaxMonoidal.μ (Over.pullback b) U.X Z.X ≫
      (Over.pullback b).map (semidirectProductIso hP hZ hU).hom.hom.hom
  rw [semidirectProductIso_hom hPb hZb hUb, semidirectProductIso_hom hP hZ hU]
  exact (multiplication_baseChange b hP hZ hU).symm

end Langlands.GroupScheme.Dynamic
