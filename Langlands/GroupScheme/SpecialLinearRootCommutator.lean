import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.SpecialLinearRootGroups
import Langlands.GroupScheme.Rational.RootSubgroup

/-! # Transvections and root commutators for the split special linear group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SpecialLinear

variable {n : Type} [Fintype n] [DecidableEq n] {x y z : n}

section Matrix

variable {A : Type u} [CommRing A]

/-- The diagonal torus scales the transvection coefficient by the quotient of its entries. -/
theorem torusUnits_conjugate_transvection (p : n) (hxy : x ≠ y)
    (τ : ULift.{u} (OffPivot p) → Aˣ) (r : A) :
    torusUnits p A τ * Matrix.SpecialLinearGroup.transvection hxy r * (torusUnits p A τ)⁻¹ =
      Matrix.SpecialLinearGroup.transvection hxy
        ((↑(torusWeights p τ x * (torusWeights p τ y)⁻¹) : A) * r) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    coe_torusUnits, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, add_left_cancel_iff]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : x = i <;> by_cases hj : y = j <;>
    simp [hi, hj, mul_comm, mul_left_comm]

/-- The elementary commutator relation for three distinct indices over a commutative ring. -/
theorem transvection_commutator (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (r s : A) :
    Matrix.SpecialLinearGroup.transvection hxy r * Matrix.SpecialLinearGroup.transvection hyz s *
      (Matrix.SpecialLinearGroup.transvection hxy r)⁻¹ *
      (Matrix.SpecialLinearGroup.transvection hyz s)⁻¹ =
        Matrix.SpecialLinearGroup.transvection hxz (r * s) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mul, Matrix.mul_add,
    hxz.symm, hyz.symm, add_assoc, add_comm, add_left_comm]

end Matrix

variable (p : n) (F : Type u) [Field F]
local notation "R" => CommRingCat.of F

/-- The root character on arbitrary test points, in diagonal coordinates. -/
theorem pointsEquiv_rootChar {T : Over (Spec R)}
    (t : T ⟶ (splitTorus (Spec R) (ULift.{u} (OffPivot p))).X) (x y : n) :
    Gm.pointsEquiv (Spec R) T (t ≫ (CommGroupScheme.groupHom (rootChar p F x y)).hom.hom) =
      let τ := splitTorus.pointsEquiv (ULift.{u} (OffPivot p)) T t
      torusWeights p τ x * (torusWeights p τ y)⁻¹ := by
  exact (splitTorus.pointsEquiv_characterLatticeEquiv_symm F (ULift.{u} (OffPivot p))
    (fun c => (weightCoord p x - weightCoord p y) c.down) t).trans
      (prod_zpow_weightCoord_sub p _ x y)

/-- The special linear point with matrix `1 + r Eₓᵧ`. -/
def transvectionPoint (hxy : x ≠ y) {T : Over (Spec R)} (r : Γ(T.left, ⊤)) :
    T ⟶ (groupScheme n R).X :=
  (pointsEquiv n R T).symm (Matrix.SpecialLinearGroup.transvection hxy r)

theorem pointsEquiv_comp_transvectionPoint (hxy : x ≠ y) {T T' : Over (Spec R)}
    (a : T' ⟶ T) (r : Γ(T.left, ⊤)) :
    pointsEquiv n R T' (a ≫ transvectionPoint F hxy (T := T) r) =
      Matrix.SpecialLinearGroup.transvection hxy (a.left.appTop r) := by
  rw [pointsEquiv_naturality, transvectionPoint, MulEquiv.apply_symm_apply,
    Root.map_transvection]

/-- The transvection belongs to the relative root subgroup for `w(x) - w(y)` on every test. -/
theorem transvectionPoint_mem_subgroup (hxy : x ≠ y) {T : Over (Spec R)} (r : Γ(T.left, ⊤)) :
    transvectionPoint F hxy (T := T) r ∈
      (RelativeRoot.subgroup (diagonalTorus p R) (rootChar p F x y)).carrier T := by
  let L := AffineLine.scheme (Spec R)
  let e := transvectionPoint F hxy (T := T ⊗ L)
    ((snd T L).left.appTop (AffineLine.coord (Spec R)) * (fst T L).left.appTop r)
  have he (V : Over (Spec R)) (a : V ⟶ T ⊗ L) :
      pointsEquiv n R V (a ≫ e) = Matrix.SpecialLinearGroup.transvection hxy
        (((a ≫ snd T L).left.appTop (AffineLine.coord (Spec R))) *
          (a ≫ fst T L).left.appTop r) := by
    simp only [e, pointsEquiv_comp_transvectionPoint, map_mul, Over.comp_left,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  refine ⟨e, ?_, ?_⟩
  · apply (pointsEquiv n R _).injective
    rw [he, whiskerLeft_snd, whiskerLeft_fst, ← AffineLine.homEquiv_apply,
      ← Category.assoc, AffineLine.homEquiv_comp_unitInclusion, pointsEquiv_rootChar]
    simp only [RelativeRoot.orbit, AutomorphicAction.conjugation_act, map_mul, map_inv,
      pointsEquiv_diagonalTorus, pointsEquiv_comp_transvectionPoint,
      torusUnits_conjugate_transvection]
  · apply (pointsEquiv n R _).injective
    rw [Dynamic.evalZero, he, lift_snd, ← AffineLine.homEquiv_apply,
      AffineLine.homEquiv_comp_zeroSection, zero_mul,
      Matrix.SpecialLinearGroup.transvection_coeff_zero, map_one]

/-- On tests with nonzero global section ring, the roots `xy` and `yz` admit points
whose commutator is a nonidentity point of the `xz` root subgroup. -/
theorem exists_root_commutator (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (T : Over (Spec R)) [Nontrivial Γ(T.left, ⊤)] :
    ∃ a b : T ⟶ (groupScheme n R).X,
      a ∈ (RelativeRoot.subgroup (diagonalTorus p R) (rootChar p F x y)).carrier T ∧
      b ∈ (RelativeRoot.subgroup (diagonalTorus p R) (rootChar p F y z)).carrier T ∧
      a * b * a⁻¹ * b⁻¹ ∈
        (RelativeRoot.subgroup (diagonalTorus p R) (rootChar p F x z)).carrier T ∧
      a * b * a⁻¹ * b⁻¹ ≠ 1 := by
  let a := transvectionPoint F hxy (T := T) 1
  let b := transvectionPoint F hyz (T := T) 1
  have h : a * b * a⁻¹ * b⁻¹ = transvectionPoint F hxz (T := T) 1 := by
    apply (pointsEquiv n R T).injective
    simp only [a, b, transvectionPoint, map_mul, map_inv, MulEquiv.apply_symm_apply,
      transvection_commutator hxy hyz hxz, one_mul]
  refine ⟨a, b, transvectionPoint_mem_subgroup p F hxy 1,
    transvectionPoint_mem_subgroup p F hyz 1, ?_⟩
  rw [h]
  refine ⟨transvectionPoint_mem_subgroup p F hxz 1, fun h1 => ?_⟩
  have hm := congrArg (pointsEquiv n R T) h1
  rw [transvectionPoint, MulEquiv.apply_symm_apply, map_one] at hm
  have hentry := congrArg (fun M : Matrix.SpecialLinearGroup n Γ(T.left, ⊤) =>
    (M : Matrix n n Γ(T.left, ⊤)) x z) hm
  simp [Matrix.SpecialLinearGroup.transvection_coe, hxz] at hentry

end Langlands.GroupScheme.SpecialLinear
