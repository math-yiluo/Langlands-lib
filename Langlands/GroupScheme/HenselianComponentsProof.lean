import Langlands.GroupScheme.HenselianComponents
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothBaseChangeProof
import Langlands.GroupScheme.RelativeIdentityComponent.OverField
import Langlands.GroupScheme.AlgebraicallyClosedComponentProof
import Langlands.CommutativeAlgebra.HenselianSections

/-! # Reduction and the relative identity component over a Henselian ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open scoped HenselianComponents
open IdentityComponent RelativeIdentityComponent

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
  (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom]

/-- Every rational point on a field quotient lifts to an integral section. -/
theorem baseChangeSectionHom_surjective_of_henselian [HenselianLocalRing R]
    (hK : Function.Surjective (algebraMap R K)) :
    Function.Surjective (baseChangeSectionHom (Spec.algebraMap R K) G) := by
  intro y
  let b := Spec.algebraMap R K
  let p := baseChangeBasePointsEquiv b G y
  obtain ⟨a, ha, hba⟩ :=
    Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective
      hK G.X.hom p.left (Over.w p)
  refine ⟨Over.homMk a ha, ?_⟩
  apply (baseChangeBasePointsEquiv b G).injective
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst]
  exact hba

variable {G} {H : GroupScheme (Spec (CommRingCat.of R))} {i : H ⟶ G}

/-- A connected field fibre is unchanged by passage to the relative identity component. -/
theorem IsRelativeIdentityComponent.isIso_field (hi : IsRelativeIdentityComponent G i)
    (F : Type u) [Field F] [Algebra R F]
    [ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap R F)).obj G).X.left] :
    IsIso ((GroupScheme.baseChange (Spec.algebraMap R F)).map i) := by
  let j := (GroupScheme.baseChange (Spec.algebraMap R F)).map i
  have hj := smoothBaseChange _ G inferInstance H i hi _ (Spec.algebraMap R F)
  have : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  have : Surjective j.hom.hom.left := by
    constructor
    rw [← Set.range_eq_univ]
    exact (range_eq_connectedComponent hj).trans (PreconnectedSpace.connectedComponent_eq_univ _)
  have : IsIso ((Over.forget _).map j.hom.hom) := by
    change IsIso j.hom.hom.left
    exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  have : IsIso j.hom.hom := isIso_of_reflects_iso j.hom.hom (Over.forget _)
  let e := Grp.mkIso' (asIso j.hom.hom)
  change IsIso e.hom
  infer_instance

variable [IsAffineHom G.X.hom]

/-- The kernel condition can be tested at the unique closed point. -/
theorem reductionComponent_ker [IsLocalRing R] (hK : Function.Surjective (algebraMap R K))
    (hi : IsRelativeIdentityComponent G i) :
    (reductionComponent K G).ker = (rationalPoints.map i).range := by
  let b := Spec.algebraMap R K
  let S := (baseChange b).obj G
  have hj := smoothBaseChange _ G inferInstance H i hi _ b
  have he := (range_eq_connectedComponent hj).symm.trans
    (range_of_isPullback (overPullback_isPullback b i.hom.hom))
  have : IsLocalHom (algebraMap R K) := IsLocalHom.of_surjective _ hK
  have hb : b (basePoint K) = IsLocalRing.closedPoint R :=
    IsLocalRing.comap_closedPoint (algebraMap R K)
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  ext x
  change baseChangeSectionHom b G x ∈ (rationalComponentProjection S).ker ↔ _
  rw [ker_rationalComponentProjection, mem_rationalIdentitySubgroup_iff]
  change _root_.ConnectedComponents.mk ((baseChangeSectionHom b G x).left (basePoint K)) =
    _root_.ConnectedComponents.mk (identityPoint S) ↔ _
  rw [_root_.ConnectedComponents.coe_eq_coe', he, Set.mem_preimage]
  change ((baseChangeSectionHom b G x).left ≫ pullback.fst G.X.hom b) (basePoint K) ∈
    Set.range i.hom.hom.left ↔ _
  rw [baseChangeSectionHom_fst, Scheme.Hom.comp_apply, hb]
  constructor
  · intro hx
    have hr : Set.range x.left ⊆ Set.range i.hom.hom.left := by
      rintro _ ⟨z, rfl⟩
      exact ((IsLocalRing.specializes_closedPoint z).map x.left.continuous).mem_open
        (IsOpenImmersion.isOpen_range _) hx
    exact ⟨FiniteEtaleImage.liftOver i.hom.hom x hr, FiniteEtaleImage.liftOver_fac _ _ _⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.left (IsLocalRing.closedPoint R), rfl⟩

theorem henselianComponents : HenselianComponentsStatement.{u} := by
  intro R _ _ K _ _ _ hK G _ _ H i hi S
  have hs := baseChangeSectionHom_surjective_of_henselian G hK
  refine ⟨hs, rationalComponentEmbedding_bijective_of_isAlgClosed S, inferInstance,
    (rationalComponentProjection_surjective S).comp hs, reductionComponent_ker hK hi, ?_⟩
  intro F _ _ _
  exact hi.isIso_field F

end Langlands.GroupScheme
