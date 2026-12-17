import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent
import Langlands.GroupScheme.GaloisPointDescent

/-! # Rational and integral points in a tower of coefficient fields -/

noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPointComparison

variable (F E L : Type u) [Field F] [Field E] [Field L] [Algebra F E]
  [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  (G : GroupScheme (Spec (CommRingCat.of F)))

local notation "S" => rationalPoints (baseChanged F E G)
local notation "T" => rationalPoints (baseChanged F L G)

/-- Extend coefficients on the rational points of two base changes of `G`. -/
def rationalTowerExtend : S →* T :=
  (baseChangeCoeffEquiv F L G).symm.toMonoidHom.comp
    ((G.affinePointMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom F E L))).comp
      (baseChangeCoeffEquiv F E G).toMonoidHom)

theorem baseChangeCoeffEquiv_rationalTowerExtend (x : S) :
    baseChangeCoeffEquiv F L G (rationalTowerExtend F E L G x) =
      G.affinePointMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom F E L))
        (baseChangeCoeffEquiv F E G x) :=
  MulEquiv.apply_symm_apply _ _

variable [IsAffine G.X.left]

theorem coordinates_rationalTowerExtend (x : S) (a : AffineCoordinateRing F G.X) :
    GaloisPoint.coordinates F G L (baseChangeCoeffEquiv F L G (rationalTowerExtend F E L G x)) a =
      algebraMap E L (GaloisPoint.coordinates F G E (baseChangeCoeffEquiv F E G x) a) := by
  rw [baseChangeCoeffEquiv_rationalTowerExtend, GaloisPoint.coordinates_apply,
    GaloisPoint.coordinates_apply]
  exact G.affinePointEvaluation_map (CommAlgCat.ofHom (IsScalarTower.toAlgHom F E L)) _ a

theorem coordinates_rationalConjugate_iterate (σ : L ≃ₐ[F] L) (n : ℕ) (x : T)
    (a : AffineCoordinateRing F G.X) :
    GaloisPoint.coordinates F G L
      (baseChangeCoeffEquiv F L G ((rationalConjugate F L G σ)^[n] x)) a =
        (σ ^ n) (GaloisPoint.coordinates F G L (baseChangeCoeffEquiv F L G x) a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', baseChangeCoeffEquiv_rationalConjugate,
      GaloisPoint.coordinates_conjugate, ih, pow_succ', AlgEquiv.mul_apply]

/-- Descent under an iterate when the corresponding fixed field is given. -/
theorem rationalConjugate_iterate_eq_iff (σ : L ≃ₐ[F] L) (n : ℕ)
    (h : ∀ z, (σ ^ n) z = z ↔ z ∈ Set.range (algebraMap E L)) (x : T) :
    (rationalConjugate F L G σ)^[n] x = x ↔ ∃ y, rationalTowerExtend F E L G y = x := by
  let f := GaloisPoint.coordinates F G L (baseChangeCoeffEquiv F L G x)
  let i := IsScalarTower.toAlgHom F E L
  constructor
  · intro hx
    have hf (a) : f a ∈ i.range := by
      apply (h _).mp
      unfold f
      rw [← coordinates_rationalConjugate_iterate, hx]
    let e := AlgEquiv.ofInjective i (algebraMap E L).injective
    let g := e.symm.toAlgHom.comp (f.codRestrict i.range hf)
    refine ⟨(baseChangeCoeffEquiv F E G).symm ((GaloisPoint.coordinates F G E).symm g), ?_⟩
    apply (baseChangeCoeffEquiv F L G).injective
    apply (GaloisPoint.coordinates F G L).injective
    ext a
    rw [coordinates_rationalTowerExtend, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict i.range hf a))
  · rintro ⟨y, rfl⟩
    apply (baseChangeCoeffEquiv F L G).injective
    apply (GaloisPoint.coordinates F G L).injective
    ext a
    rw [coordinates_rationalConjugate_iterate, h, coordinates_rationalTowerExtend]
    exact Set.mem_range_self _

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.IntegralModel
open GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F G)
  (E L : Type u) [Field E] [Field L] [ValuativeRel E] [ValuativeRel L]
  [Algebra F E] [Algebra F L] [ValuativeExtension F E] [ValuativeExtension F L]

private instance modelAffineForTower : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

theorem mem_baseChangeValued_iff_evaluation (x : rationalPoints (baseChanged F L G)) :
    x ∈ (M.baseChangeValued L).integralPoints ↔
      ∀ a : AffineCoordinateRing ↥𝒪[F] M.group.X,
        G.affinePointEvaluation (CommAlgCat.of F L) (baseChangeCoeffEquiv F L G x)
          (M.genericCoordinate a) ∈ Set.range (algebraMap ↥𝒪[L] L) := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  rw [← M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates ↥𝒪[L] L,
    mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]
  rfl

variable [Algebra E L] [IsScalarTower F E L] [ValuativeExtension E L]

/-- Integrality for a supplied model is preserved and reflected in the tower. -/
theorem mem_integralPoints_rationalTowerExtend_iff (x : rationalPoints (baseChanged F E G)) :
    rationalTowerExtend F E L G x ∈ (M.baseChangeValued L).integralPoints ↔
      x ∈ (M.baseChangeValued E).integralPoints := by
  rw [mem_baseChangeValued_iff_evaluation, mem_baseChangeValued_iff_evaluation,
    baseChangeCoeffEquiv_rationalTowerExtend]
  apply forall_congr'
  intro a
  erw [G.affinePointEvaluation_map]
  exact integerRange_intersection (L := L) (F := E) _

end Langlands.GroupScheme.IntegralModel
