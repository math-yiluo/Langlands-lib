import Langlands.GroupScheme.FormIsometry
import Langlands.GroupScheme.Dynamic.GeneralLinearDecomposition
import Langlands.GroupScheme.Dynamic.ActionFunctoriality
import Langlands.GroupScheme.Dynamic.ActionConjugation
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Dynamic.GeneralLinearCellBlock
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.SchemeDecomposition

/-!
# The Levi projection of a block parabolic subgroup of an isometry group scheme

For a Gram matrix `J` and integer weights `e` with `e i + e j = 0` whenever `J i j ≠ 0` (and
`∑ e i = 0` when the determinant is cut), the diagonal cocharacter `t ↦ diag(t ^ e i)` of `GL_n`
lands in the isometry group scheme of `J`. The block parabolic and block Levi subgroup schemes of
`FormIsometry` are its dynamic subgroups `P(λ)` and `Z(λ)`, and the limit at zero gives the Levi
projection `parabolic J sl e ⟶ levi J sl e`, a retraction of the Levi inclusion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.GroupScheme.FormIsometry

open _root_.Langlands.GroupScheme.GeneralLinear

variable {n : Type} [Fintype n] [DecidableEq n] {R : CommRingCat.{u}}

section Weight

variable (J : Matrix n n R) (sl : Prop) [Decidable sl] (e : n → ℤ)

/-- Weights `e` are compatible with the form `J`: `e i + e j = 0` whenever `J i j ≠ 0`, and
`∑ i, e i = 0` when the determinant is cut. -/
def IsFormWeight : Prop :=
  (∀ i j, J i j ≠ 0 → e i + e j = 0) ∧ (sl → ∑ i, e i = 0)

variable {J sl e}

/-- For compatible weights the diagonal matrices `diag(t ^ e i)` are isometries. -/
theorem diagonalUnits_mem_subgroup (he : IsFormWeight J sl e) (A : Type u) [CommRing A]
    [Algebra R A] (t : Aˣ) : diagonalUnits A e t ∈ subgroup J sl A := by
  rw [mem_subgroup_iff, coe_diagonalUnits]
  refine ⟨?_, fun hsl => ?_⟩
  · ext i j
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    by_cases hJ : J i j = 0
    · rw [hJ, map_zero, mul_zero, zero_mul]
    · rw [mul_comm ((t ^ e i : Aˣ) : A), mul_assoc, ← Units.val_mul, ← zpow_add, he.1 i j hJ,
        zpow_zero, Units.val_one, mul_one]
  · have key : ∀ s : Finset n, ∏ i ∈ s, t ^ e i = t ^ (∑ i ∈ s, e i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
    rw [Matrix.det_diagonal, ← Units.coe_prod, key, he.2 hsl, zpow_zero, Units.val_one]

/-- The diagonal cocharacter `t ↦ diag(t ^ e i)` of the isometry group scheme, for compatible
weights. -/
def cocharacter (he : IsFormWeight J sl e) : (Gm (Spec R)).toGrp ⟶ groupScheme J sl :=
  (Corepresented.isRepresentedBy_cutHom (isCutOutBy J sl)).liftOfLE
    (diagonalCocharacter n R e) (by
      intro T x hx
      obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.1 hx
      change pointsEquiv n R T (t ≫ (diagonalCocharacter n R e).hom.hom) ∈
        subgroup J sl ((algΓ R).obj T).unop
      rw [pointsEquiv_diagonalCocharacter]
      exact diagonalUnits_mem_subgroup he _ _)

/-- Composed with the inclusion into `GL_n`, it is the diagonal cocharacter of `GL_n`. -/
theorem cocharacter_comp_inclusion (he : IsFormWeight J sl e) :
    cocharacter he ≫ inclusion J sl = diagonalCocharacter n R e :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

/-- The inclusion into `GL_n` intertwines conjugation along the two cocharacters. -/
theorem isEquivariant_inclusion (he : IsFormWeight J sl e) :
    (AutomorphicAction.cocharacterAction (cocharacter he)).IsEquivariant
      (AutomorphicAction.cocharacterAction (diagonalCocharacter n R e)) (inclusion J sl) := by
  intro T t g
  rw [AutomorphicAction.cocharacterAction_act, AutomorphicAction.cocharacterAction_act,
    ← cocharacter_comp_inclusion he, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  simp only [Category.assoc]
  rfl

end Weight

section Subgroups

variable (J : Matrix n n R) (sl : Prop) [Decidable sl] (e : n → ℤ)

/-- On every test scheme, the block parabolic subgroup scheme of the isometry group scheme is the
preimage of the block parabolic subgroup of `GL_n`. -/
theorem range_parabolicHom :
    SubgroupFunctor.range (parabolicHom J sl e) = (blockParabolic n R e).comap (inclusion J sl) := by
  refine (Corepresented.range_cutHom (isCutOutBy_parabolic J sl e)).trans ?_
  ext T x
  have h : pointsEquiv n R T (x ≫ (inclusion J sl).hom.hom) =
      (Corepresented.pointsEquiv _ (Corepresented.cutCorepresentableBy (isCutOutBy J sl)) T
        x).val :=
    Corepresented.groupSchemeMap_points _ _ _ x
  change _ ↔ pointsEquiv n R T (x ≫ (inclusion J sl).hom.hom) ∈ blockParabolicSubgroup _ e
  rw [h]
  exact Iff.rfl

/-- On every test scheme, the block Levi subgroup scheme inside the block parabolic is the
preimage of the block Levi subgroup of `GL_n`. -/
theorem range_leviHom :
    SubgroupFunctor.range (leviHom J sl e) =
      ((blockLevi n R e).comap (inclusion J sl)).comap (parabolicHom J sl e) := by
  refine (Corepresented.range_cutHom (isCutOutBy_levi J sl e)).trans ?_
  ext T x
  have h1 : pointsEquiv n R T ((x ≫ (parabolicHom J sl e).hom.hom) ≫ (inclusion J sl).hom.hom) =
      (Corepresented.pointsEquiv _ (Corepresented.cutCorepresentableBy (isCutOutBy J sl)) T
        (x ≫ (parabolicHom J sl e).hom.hom)).val :=
    Corepresented.groupSchemeMap_points _ _ _ _
  have h2 : Corepresented.pointsEquiv _ (Corepresented.cutCorepresentableBy (isCutOutBy J sl)) T
        (x ≫ (parabolicHom J sl e).hom.hom) =
      (Corepresented.pointsEquiv _
        (Corepresented.cutCorepresentableBy (isCutOutBy_parabolic J sl e)) T x).val :=
    Corepresented.groupSchemeMap_points _ _ _ x
  change _ ↔ pointsEquiv n R T ((x ≫ (parabolicHom J sl e).hom.hom) ≫ (inclusion J sl).hom.hom) ∈
    blockLeviSubgroup _ e
  rw [h1, h2]
  exact Iff.rfl

/-- On every test scheme, the block Levi subgroup scheme of the isometry group scheme is the
preimage of the block Levi subgroup of `GL_n`. -/
theorem range_leviHom_comp_parabolicHom :
    SubgroupFunctor.range (leviHom J sl e ≫ parabolicHom J sl e) =
      (blockLevi n R e).comap (inclusion J sl) := by
  ext T x
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≫ (leviHom J sl e).hom.hom ∈ (SubgroupFunctor.range (leviHom J sl e)).carrier T :=
      ⟨y, rfl⟩
    rw [range_leviHom] at hy
    change ((y ≫ (leviHom J sl e).hom.hom) ≫ (parabolicHom J sl e).hom.hom) ≫
      (inclusion J sl).hom.hom ∈ (blockLevi n R e).carrier T at hy
    change (y ≫ (leviHom J sl e).hom.hom ≫ (parabolicHom J sl e).hom.hom) ≫
      (inclusion J sl).hom.hom ∈ (blockLevi n R e).carrier T
    rwa [← Category.assoc y]
  · intro hx
    change x ≫ (inclusion J sl).hom.hom ∈ (blockLevi n R e).carrier T at hx
    have hxP : x ∈ (SubgroupFunctor.range (parabolicHom J sl e)).carrier T := by
      rw [range_parabolicHom]
      exact blockLeviSubgroup_le_blockParabolicSubgroup _ _ hx
    obtain ⟨z, rfl⟩ := hxP
    have hz : z ∈ (SubgroupFunctor.range (leviHom J sl e)).carrier T := by
      rw [range_leviHom]
      exact hx
    obtain ⟨y, rfl⟩ := hz
    exact ⟨y, rfl⟩

end Subgroups

section Dynamic

variable {J : Matrix n n R} {sl : Prop} [Decidable sl] {e : n → ℤ}

instance mono_parabolicHom : Mono (parabolicHom J sl e).hom.hom :=
  Corepresented.mono_cutHom _

instance mono_leviHom : Mono (leviHom J sl e).hom.hom :=
  Corepresented.mono_cutHom _

instance mono_leviHom_comp_parabolicHom :
    Mono (leviHom J sl e ≫ parabolicHom J sl e).hom.hom :=
  inferInstanceAs (Mono ((leviHom J sl e).hom.hom ≫ (parabolicHom J sl e).hom.hom))

/-- The block parabolic subgroup scheme is the dynamic parabolic `P(λ)` of the diagonal
cocharacter. -/
theorem isRepresentedBy_parabolic (he : IsFormWeight J sl e) :
    (Dynamic.parabolic (cocharacter he)).IsRepresentedBy (parabolicHom J sl e) := by
  refine ⟨inferInstance, ?_⟩
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup (cocharacter he) (inclusion J sl)
      (isClosedSubgroup_inclusion J sl), cocharacter_comp_inclusion,
    parabolic_diagonalCocharacter, range_parabolicHom]

/-- The block Levi subgroup scheme is the dynamic centralizer `Z(λ)` of the diagonal
cocharacter. -/
theorem isRepresentedBy_levi (he : IsFormWeight J sl e) :
    (Dynamic.centralizer (cocharacter he)).IsRepresentedBy
      (leviHom J sl e ≫ parabolicHom J sl e) := by
  refine ⟨inferInstance, ?_⟩
  rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup (cocharacter he) (inclusion J sl)
      (isClosedSubgroup_inclusion J sl), cocharacter_comp_inclusion,
    centralizer_diagonalCocharacter, range_leviHom_comp_parabolicHom]

/-- The Levi projection of the block parabolic onto its block Levi subgroup: the limit at zero
of conjugation by the diagonal cocharacter. -/
def leviProjection (he : IsFormWeight J sl e) : parabolic J sl e ⟶ levi J sl e :=
  Dynamic.limitGroupHom (isRepresentedBy_parabolic he) (isRepresentedBy_levi he)

/-- The Levi projection restricts to the identity on the block Levi subgroup. -/
theorem leviHom_comp_leviProjection (he : IsFormWeight J sl e) :
    leviHom J sl e ≫ leviProjection he = 𝟙 _ := by
  have h : Dynamic.centralizerToParabolic (isRepresentedBy_parabolic he)
      (isRepresentedBy_levi he) = leviHom J sl e := by
    apply (Grp.forget (Over (Spec R))).map_injective
    apply (cancel_mono (parabolicHom J sl e).hom.hom).mp
    exact congrArg (fun f => f.hom.hom)
      (Dynamic.centralizerToParabolic_comp (isRepresentedBy_parabolic he)
        (isRepresentedBy_levi he))
  rw [← h]
  exact Dynamic.centralizerToParabolic_comp_limitGroupHom _ _

/-- On points, the Levi projection is the block diagonal part: for a point `x` of the block
parabolic over any test scheme `T`, its matrix is block upper triangular and the matrix of its
Levi projection is the block diagonal part of that matrix. -/
theorem pointsEquiv_leviProjection (he : IsFormWeight J sl e) {T : Over (Spec R)}
    (x : T ⟶ (parabolic J sl e).X) :
    ∃ hx : (x ≫ (parabolicHom J sl e).hom.hom) ≫ (inclusion J sl).hom.hom ∈
        (blockParabolic n R e).carrier T,
      pointsEquiv n R T (((x ≫ (leviProjection he).hom.hom) ≫
          (leviHom J sl e ≫ parabolicHom J sl e).hom.hom) ≫ (inclusion J sl).hom.hom) =
        blockLeviProjection Γ(T.left, ⊤) e
          ⟨pointsEquiv n R T ((x ≫ (parabolicHom J sl e).hom.hom) ≫ (inclusion J sl).hom.hom),
            hx⟩ := by
  have hl := Dynamic.limitGroupHom_comp (isRepresentedBy_parabolic he) (isRepresentedBy_levi he) x
  have hL := Dynamic.hasLimit_limit (cocharacter he)
    ((isRepresentedBy_parabolic he).pointsEquiv T x)
  rw [← hl, SubgroupFunctor.IsRepresentedBy.pointsEquiv_apply_coe] at hL
  have hL' := Dynamic.HasLimit.comp_hom (cocharacter he) (inclusion J sl) hL
  rw [cocharacter_comp_inclusion] at hL'
  exact (hasLimit_diagonalCocharacter_iff e).1 hL'

end Dynamic

end Langlands.GroupScheme.FormIsometry
