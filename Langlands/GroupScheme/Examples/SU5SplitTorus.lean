import Langlands.GroupScheme.Examples.HermitianMatrixGroupSplitting
import Langlands.GroupScheme.Examples.HermitianHyperbolicSplitTorus
import Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots

/-! # A maximal split torus of the special unitary group on two hyperbolic planes and a line -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SU5

open HermitianMatrix HermitianRoot.MultiHyperbolic

abbrev Idx := Index (Fin 2) (Fin 1)

abbrev middle : Idx := .inr (.inl 0)
abbrev pos (i : Fin 2) : Idx := .inl i
abbrev neg (i : Fin 2) : Idx := .inr (.inr i)

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]

omit [Field k] [Algebra k L] [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L] in
theorem gram_sq : (gram (α := Fin 2) (1 : Matrix (Fin 1) (Fin 1) L)) * gram 1 = 1 := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, gram, Matrix.one_apply]

/-- Two mutually orthogonal hyperbolic planes and one line of norm one. -/
def form : Form (SU3Root.fieldInvolution k L) Idx where
  gram := ⟨gram 1, gram 1, gram_sq L, gram_sq L⟩
  hermitian := by
    change HermitianMatrix.adjoint _ (gram 1) = gram 1
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [HermitianMatrix.adjoint, gram, Matrix.one_apply, eq_comm, apply_ite]

theorem gram_eq : ((form k L).gram : Matrix Idx Idx L) = gram (1 : Matrix (Fin 1) (Fin 1) L) := rfl

abbrev group := GroupModel.groupScheme k L (form k L)

abbrev torus (F : Type u) [Field F] :=
  splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin 2))

/-- The two parameters act by reciprocal weights on each hyperbolic pair. -/
def inclusion : (torus k).toGrp ⟶ group k L :=
  torusHom (form k L) 1 (gram_eq k L) (GroupModel.presentation k L (form k L))

theorem reductive : IsConnectedReductive (group k L) :=
  GroupModel.isConnectedReductive k L (form k L) middle

theorem splitRank_le_two : splitRank (group k L) ≤ 2 := by
  classical
  have := (reductive k L).smooth
  have hcard : Fintype.card Idx = 5 := by simp [Idx, Index]
  let r : Idx ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  let J := (form k L).reindex r
  let p := (GroupModel.presentation k L (form k L)).reindex r
  let ρ (T : Over (Spec (CommRingCat.of k))) :
      (T ⟶ (group k L).X) →* Matrix.GeneralLinearGroup (Fin 5)
        (SpecialLinear.WeilRoot.tensorAlgebra k L T) :=
    (HermitianMatrix.SchemeModel.tensorPoints k L J T).subtype.comp
      (p.pointsEquiv T).toMonoidHom
  have hinj (T) : Function.Injective (ρ T) := by
    intro x y h
    exact (p.pointsEquiv T).injective (Subtype.ext h)
  have hupper : splitRank (group k L) ≤ (J.wittIndex : ℕ∞) :=
    splitRank_le_wittIndex_of_matrixRepresentation J ρ hinj
      (fun a x => p.matrix_naturality a x) (fun T x => (p.pointsEquiv T x).property.1)
  have h2 := J.two_mul_wittIndex_le_card
  rw [Fintype.card_fin] at h2
  have h : J.wittIndex ≤ 2 := by omega
  exact hupper.trans (by exact_mod_cast h)

theorem maximal : IsMaximalSplitTorus (inclusion k L) := by
  have := (reductive k L).smooth
  refine IsSplitSubtorus.isMaximalSplitTorus_of_splitRank_le
    ⟨isSplitTorus_splitTorus _, isClosedSubgroup_torusHom (form k L) 1 (gram_eq k L)
      (GroupModel.presentation k L (form k L))⟩ (ULift.{u} (Fin 2)) (Iso.refl _) ?_
  simpa using splitRank_le_two k L


section Weights

open CategoryTheory.Limits SpecialLinear

variable (F : Type u) [Field F]


/-- The coordinate characters in plane order. -/
abbrev coord (i : Fin 2) : characterLattice (torus F) :=
  splitTorus.proj _ (ULift.{u} (Fin 2)) ⟨i⟩

/-- The five weights of the defining representation over the splitting field. -/
def weight : Idx → characterLattice (torus F) :=
  Sum.elim (coord F) (Sum.elim (fun _ => 0) (fun i => -coord F i))

theorem weight_points {T : Over (Spec (CommRingCat.of F))} (s : T ⟶ (torus F).X) (i : Idx) :
    Gm.pointsEquiv _ T (s ≫ (CommGroupScheme.groupHom (weight F i)).hom.hom) =
      weights (fun j : Fin 2 => splitTorus.pointsEquiv (ULift.{u} (Fin 2)) T s ⟨j⟩) i := by
  rcases i with i | i | i
  · rfl
  · simp only [weight, Sum.elim_inr, Sum.elim_inl, comp_groupHom_zero, map_one, weights_middle]
  · have h : s ≫ (CommGroupScheme.groupHom (-coord F i)).hom.hom =
        (s ≫ (CommGroupScheme.groupHom (coord F i)).hom.hom)⁻¹ :=
      congrArg Additive.toMul (map_neg (evalPoint s) (coord F i))
    simp only [weight, Sum.elim_inr, h, map_inv, weights_bottom]
    rfl

/-- The two-parameter torus in the diagonal torus of `SL₅`, with middle pivot. -/
def diagonalMap : torus F ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (OffPivot middle)) :=
  Additive.ofMul (Pi.lift (fun a : (ULift.{u} (OffPivot middle)) => CommGroupScheme.groupHom (weight F a.down.val)))

theorem diagonalMap_proj (a : (ULift.{u} (OffPivot middle))) :
    diagonalMap F ≫ splitTorus.proj _ (ULift.{u} (OffPivot middle)) a = weight F a.down.val := by
  change Pi.lift (fun b : (ULift.{u} (OffPivot middle)) => CommGroupScheme.groupHom (weight F b.down.val)) ≫
    Pi.π (fun _ : (ULift.{u} (OffPivot middle)) => (Gm (Spec (CommRingCat.of F))).toGrp) a = _
  exact Pi.lift_comp_π _ _

theorem diagonalMap_weights {T : Over (Spec (CommRingCat.of F))} (s : T ⟶ (torus F).X)
    (i : Idx) :
    torusWeights middle (splitTorus.pointsEquiv (ULift.{u} (OffPivot middle)) T
      (s ≫ (CommGroupScheme.groupHom (diagonalMap F)).hom.hom)) i =
    weights (fun j : Fin 2 => splitTorus.pointsEquiv (ULift.{u} (Fin 2)) T s ⟨j⟩) i := by
  let v := splitTorus.pointsEquiv (ULift.{u} (OffPivot middle)) T (s ≫ (CommGroupScheme.groupHom (diagonalMap F)).hom.hom)
  let t := fun j : Fin 2 => splitTorus.pointsEquiv (ULift.{u} (Fin 2)) T s ⟨j⟩
  have hv (a : (ULift.{u} (OffPivot middle))) : v a = weights t a.down.val := by
    unfold v
    rw [← splitTorus.comp_proj, ← comp_groupHom_comp, diagonalMap_proj, weight_points]
  by_cases hi : i = middle
  · subst i
    have hw : ∏ i : Idx, weights t i = 1 := by
      simp only [Idx, Index, Fintype.prod_sum_type, weights_top, weights_middle, weights_bottom,
        Finset.prod_const_one, one_mul]
      rw [← Finset.prod_mul_distrib]
      simp
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ middle] at hw
    have hp : ∏ a : (ULift.{u} (OffPivot middle)), v a = ∏ c : OffPivot middle, weights t c.val :=
      Fintype.prod_equiv Equiv.ulift _ _ hv
    change torusWeights middle v middle = weights t middle
    rw [torusWeights_pivot, hp]
    exact (eq_inv_of_mul_eq_one_left hw).symm
  · exact (torusWeights_val middle v ⟨i, hi⟩).trans (hv ⟨⟨i, hi⟩⟩)

theorem restrict_rootChar (x y : Idx) :
    diagonalMap F ≫ rootChar middle F x y = weight F x - weight F y := by
  apply CommGroupScheme.hom_ext_points
  intro T s
  apply (Gm.pointsEquiv _ T).injective
  have h : s ≫ (CommGroupScheme.groupHom (weight F x - weight F y)).hom.hom =
        (s ≫ (CommGroupScheme.groupHom (weight F x)).hom.hom) *
          (s ≫ (CommGroupScheme.groupHom (weight F y)).hom.hom)⁻¹ :=
    (congrArg Additive.toMul ((evalPoint s).map_sub _ _)).trans (div_eq_mul_inv _ _)
  rw [h, map_mul, map_inv, weight_points, weight_points, comp_groupHom_comp]
  have hr := splitTorus.pointsEquiv_characterLatticeEquiv_symm F (ULift.{u} (OffPivot middle))
    (splitTorus.characterLatticeEquiv F (ULift.{u} (OffPivot middle)) (rootChar middle F x y))
    (s ≫ (CommGroupScheme.groupHom (diagonalMap F)).hom.hom)
  rw [AddEquiv.symm_apply_apply, GeneralLinear.characterLatticeEquiv_eq,
    characterCoordEquiv_rootChar, prod_zpow_weightCoord_sub, diagonalMap_weights,
    diagonalMap_weights] at hr
  exact hr

end Weights

open Langlands.Shimura.AlgebraInvolution.SchemeModel (scalarBaseMap)

local notation "β" => scalarBaseMap k L

theorem pointsEquiv_inclusion (T : Over (Spec (CommRingCat.of k))) (s : T ⟶ (torus k).X) :
    GroupModel.pointsEquiv k L (form k L) T (s ≫ (inclusion k L).hom.hom) =
      torusMatrices (form k L) 1 (gram_eq k L) T (splitTorus.pointsEquiv (ULift.{u} (Fin 2)) T s) := by
  rw [inclusion, torusHom, comp_homOfPoints]
  exact pointsEquiv_torusPoints _ _ _ (GroupModel.presentation k L (form k L)) T s

/-- After scalar extension the split torus acts on the five lines by the specified weights. -/
theorem inclusion_splittingIso :
    (GroupScheme.baseChange β).map (inclusion k L) ≫ (GroupModel.splittingIso k L (form k L)).hom =
      CommGroupScheme.groupHom (splitTorus.commBaseChangeIso β (ULift.{u} (Fin 2))).hom ≫
        (CommGroupScheme.groupHom (diagonalMap L) ≫ SpecialLinear.diagonalTorus middle (CommRingCat.of L)) := by
  apply hom_ext_points
  intro T x
  apply (SpecialLinear.pointsEquiv Idx (CommRingCat.of L) T).injective
  change SpecialLinear.pointsEquiv _ _ T
      ((x ≫ ((GroupScheme.baseChange β).map (inclusion k L)).hom.hom) ≫
        (GroupModel.splittingIso k L (form k L)).hom.hom.hom) =
    SpecialLinear.pointsEquiv _ _ T
      (((x ≫ (splitTorus.baseChangeIso β (ULift.{u} (Fin 2))).hom.hom.hom) ≫
        (CommGroupScheme.groupHom (diagonalMap L)).hom.hom) ≫
        (SpecialLinear.diagonalTorus middle (CommRingCat.of L)).hom.hom)
  rw [GroupModel.splittingIso_hom_points, SpecialLinear.pointsEquiv_diagonalTorus]
  ext i j
  rw [GroupModel.splitPoints_apply, GroupScheme.baseChangePointsEquiv_comp, pointsEquiv_inclusion,
    torusMatrices_val, diagonal_val, SpecialLinear.coe_torusUnits]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, diagonalMap_weights,
      splitTorus.pointsEquiv_baseChangeIso_hom]
    rcases i with i | i | i
    · exact HermitianRoot.SchemeModel.coefficientSplit_includeSections_fst k L T _
    · simp only [weights_middle, Units.val_one, map_one]
      rfl
    · exact HermitianRoot.SchemeModel.coefficientSplit_includeSections_fst k L T _
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]
    rfl

end Langlands.GroupScheme.SU5
