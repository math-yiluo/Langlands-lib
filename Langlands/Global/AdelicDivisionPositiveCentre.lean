import Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Global.AdelicGLDeterminantNormOne
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.TraceFormula.DivisionAutomorphicGlobalization

/-! # The positive scalar centre of an adelic division unit group -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Matrix

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints PositiveRealTorus RestrictionSplitCentre

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation "b" => Module.finBasis F A
local notation "d" => Module.finrank F A
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "R" => Adeles F
local notation "D₀" => GroupScheme.GeneralLinear.groupScheme (Fin (Module.finrank F A)) (CommRingCat.of F)

/-- The scalar ideles as actual points of the unit group: the scalar units
`Langlands.TraceFormula.algebraUnitsScalar` at the coefficient algebra of full adeles. -/
def divisionAdelicScalar : Ideles F →* AdelicGroupPoints F D :=
  Langlands.TraceFormula.algebraUnitsScalar F A (CommAlgCat.of F R)

/-- Positive reals embedded through the diagonal archimedean scalar ideles. -/
def divisionPositiveScalar : NNRealˣ →* AdelicGroupPoints F D :=
  (divisionAdelicScalar F A).comp (PositiveRealIdeles.full F).toMonoidHom

/-- The inverse-right-regular representation sends a scalar to the inverse scalar matrix. -/
theorem rightRegularAdelic_divisionScalar (a : Ideles F) :
    GeneralLinearGroupPoints.adelicHomeomorph F (d)
      (AdelicGroupPoints.map F D D₀ (FiniteAlgebraUnits.rightRegularRepresentation (b))
        (divisionAdelicScalar F A a)) = AdelicGL.scalar F (d) a⁻¹ := by
  change (FiniteAlgebraUnits.rightRegularRepresentation (b)).affineMatrix (CommAlgCat.of F R)
    (divisionAdelicScalar F A a) = _
  rw [FiniteAlgebraUnits.affineMatrix_rightRegularRepresentation]
  let c : R := (a⁻¹).val
  have he : FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F R)
      (divisionAdelicScalar F A a) = Units.map (algebraMap R (R ⊗[F] A)).toMonoidHom a :=
    MulEquiv.apply_symm_apply _ _
  rw [he]
  apply Units.ext
  ext i j
  change FiniteAlgebraUnits.rightMulMatrix (b) R (algebraMap R (R ⊗[F] A) c) i j =
    Matrix.scalar (Fin (d)) c i j
  rw [FiniteAlgebraUnits.rightMulMatrix_apply, ← Algebra.commutes c ((b).baseChange R j),
    ← Algebra.smul_def]
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Module.Basis.repr_self, Finsupp.single_apply,
    eq_comm]

variable [Nontrivial A]

/-- A positive scalar in the canonical norm-one subgroup is the identity scalar. -/
theorem divisionPositiveScalar_eq_one_of_normOne (a : NNRealˣ)
    (ha : divisionPositiveScalar F A a ∈ normOneSubgroup F D) : a = 1 := by
  let ρ := FiniteAlgebraUnits.rightRegularRepresentation (b)
  have hm := (mapNormOne F D D₀ ρ ⟨divisionPositiveScalar F A a, ha⟩).property
  change AdelicGroupPoints.map F D D₀ ρ (divisionAdelicScalar F A (PositiveRealIdeles.full F a)) ∈
    normOneSubgroup F D₀ at hm
  rw [GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm,
    rightRegularAdelic_divisionScalar, MonoidHom.mem_ker] at hm
  change AdelicBlockDeterminantCharacter.determinantNorm F (d)
    (AdelicGL.scalar F (d) (PositiveRealIdeles.full F a)⁻¹) = 1 at hm
  rw [AdelicBlockDeterminantCharacter.determinantNorm_scalar,
    ← map_inv, PositiveRealIdeles.absoluteValue_full, ← pow_mul] at hm
  have hdeg : Module.finrank ℚ F * (d) ≠ 0 :=
    Nat.mul_ne_zero (Module.finrank_pos.ne') (Module.finrank_pos.ne')
  have hpow : ((a⁻¹).val : NNReal) ^ (Module.finrank ℚ F * (d)) = 1 :=
    congrArg Units.val hm
  have hi : a⁻¹ = 1 := Units.ext ((pow_eq_one_iff_of_nonneg zero_le hdeg).mp hpow)
  simpa using hi

/-- For a division algebra, the canonical positive subgroup is contained in the scalar image. -/
theorem canonicalSubgroup_division_le_positiveScalar
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    canonicalSubgroup F D ≤ (divisionPositiveScalar F A).range := by
  classical
  let T := canonicalTorus F D
  let i := canonicalComponent F D
  obtain ⟨I, hI, ⟨e⟩⟩ := (isSplitComponent_canonicalComponent F D).1.1.1
  let := Fintype.ofFinite I
  let j := e.inv ≫ i
  obtain ⟨m, k, hy⟩ := FiniteAlgebraUnits.exists_torusCoefficientElement_ne_zero (b) I j
  rw [canonicalSubgroup_eq_imageSubgroup F D]
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ intrinsicSubgroup F T at hx
  rw [← subgroup_eq_intrinsicSubgroup F I T e] at hx
  obtain ⟨a, rfl⟩ := hx
  let t : I → Rˣ := fun l => PositiveRealIdeles.full F (a l)
  let x := full F I T e a
  have hx' : (splitTorus.algebraPointsEquiv I R).symm t = x ≫ e.hom.hom.hom := by
    apply (splitTorus.algebraPointsEquiv I R).injective
    rw [MulEquiv.apply_symm_apply]
    exact (coordinates_full F I T e a).symm
  have hx'' : ((splitTorus.algebraPointsEquiv I R).symm t ≫ j.hom.hom) = x ≫ i.hom.hom := by
    rw [hx']
    simp only [j, Grp.comp_hom_hom, Category.assoc]
    rw [← Category.assoc e.hom.hom.hom, ← Grp.comp_hom_hom, e.hom_inv_id,
      Grp.id_hom_hom, Category.id_comp]
  let y := FiniteAlgebraUnits.torusCoefficientElement (b) I j m k
  let c : NNRealˣ := ∏ l, a l ^ m l
  have hc : splitTorus.exponentValue I t (Multiplicative.ofAdd m) = PositiveRealIdeles.full F c := by
    change (∏ l, PositiveRealIdeles.full F (a l) ^ m l) = PositiveRealIdeles.full F c
    simp only [c, map_prod, map_zpow]
  let g := FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F R) (x ≫ i.hom.hom)
  have h := FiniteAlgebraUnits.torusCoefficientElement_eigen_affine (b) I j m k R t
  rw [hx'', hc] at h
  change ((1 : R) ⊗ₜ[F] y) * (g⁻¹).val = (PositiveRealIdeles.full F c).val • (1 ⊗ₜ[F] y) at h
  have hu : IsUnit ((1 : R) ⊗ₜ[F] y) :=
    (hdiv y hy).map (Algebra.TensorProduct.includeRight : A →ₐ[F] R ⊗[F] A)
  have hg : g⁻¹ = Units.map (algebraMap R (R ⊗[F] A)).toMonoidHom (PositiveRealIdeles.full F c) := by
    apply Units.ext
    apply hu.mul_left_cancel
    rw [h, Algebra.smul_def, Algebra.commutes]
    rfl
  refine ⟨c⁻¹, (FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F R)).injective ?_⟩
  change FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F R)
    ((FiniteAlgebraUnits.affinePointsEquiv (b) (CommAlgCat.of F R)).symm
      (Units.map (algebraMap R (R ⊗[F] A)).toMonoidHom (PositiveRealIdeles.full F c⁻¹))) = g
  rw [MulEquiv.apply_symm_apply, map_inv, map_inv, ← hg, inv_inv]

/-- The canonical positive subgroup of the division group is the image of common
positive scalars at infinity. -/
theorem canonicalSubgroup_division_eq_positiveScalar (hD : IsConnectedReductive D)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    canonicalSubgroup F D = (divisionPositiveScalar F A).range := by
  have hle := canonicalSubgroup_division_le_positiveScalar F A hdiv
  refine le_antisymm hle ?_
  rintro _ ⟨a, rfl⟩
  let T := canonicalTorus F D
  let i := canonicalComponent F D
  have hC := isSplitComponent_canonicalComponent F D
  obtain ⟨I, hI, ⟨e⟩⟩ := hC.1.1.1
  let := Fintype.ofFinite I
  have := canonical_finiteIndex F D hD
  let E := normOneDecompositionMulEquiv F D T i
    (canonical_characterRestrict_injective F D centralSplitTorusCharacter hD) I e hC.1.2
  let q := E.symm (divisionPositiveScalar F A a)
  have hp : positivePointMap F D T i q.1 ∈ canonicalSubgroup F D := by
    rw [canonicalSubgroup_eq_imageSubgroup F D]
    exact ⟨q.1.val, q.1.property, rfl⟩
  obtain ⟨c, hc⟩ := hle hp
  have hq : positivePointMap F D T i q.1 * q.2.val = divisionPositiveScalar F A a :=
    E.apply_symm_apply _
  have hq' : divisionPositiveScalar F A (c⁻¹ * a) = q.2.val := by
    rw [map_mul, map_inv, ← hq, ← hc, inv_mul_cancel_left]
  have hOne : c⁻¹ * a = 1 :=
    divisionPositiveScalar_eq_one_of_normOne F A (c⁻¹ * a) (hq' ▸ q.2.property)
  have he : c = a := inv_mul_eq_one.mp hOne
  rw [← he, hc]
  exact hp

end Langlands.Global
