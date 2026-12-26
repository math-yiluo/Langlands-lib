import Langlands.Endoscopy.SimultaneousTransfer.InversionOrbit
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.MultiplicativeRationalTopology
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Torus.Lattice
import Langlands.GroupScheme.InnerAutomorphismHom

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion
open Langlands.GroupScheme
open scoped PointInstances
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (F : Type) [Field F]

/-- The algebraic group underlying the inversion chart. -/
abbrev torus := (Gm (Spec (CommRingCat.of F))).toGrp

scoped instance affineHom : IsAffineHom (torus F).X.hom := isSplitTorus_gm.isAffineHom
scoped instance smooth : Smooth (torus F).X.hom := isSplitTorus_gm.smooth
scoped instance affine : IsAffine (torus F).X.left := isAffine_of_isAffineHom (torus F).X.hom

/-- The algebraic inversion map. -/
def inverseMap : torus F ⟶ torus F := CommGroupScheme.groupHom (Gm.powerHom _ (-1))

theorem comp_inverseMap {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ (torus F).X) :
    x ≫ (inverseMap F).hom.hom = x⁻¹ := by
  unfold inverseMap
  rw [Gm.powerHom_apply, Gm.comp_zsmul_id, zpow_neg_one]

theorem inverseMap_sq : inverseMap F ≫ inverseMap F = 𝟙 _ := by
  apply hom_ext_points
  intro T x
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_inverseMap, comp_inverseMap, inv_inv,
    Grp.id_hom_hom, Category.comp_id]

/-- Inversion as a scheme automorphism. -/
def twist : torus F ≅ torus F :=
  ⟨inverseMap F, inverseMap F, inverseMap_sq F, inverseMap_sq F⟩

theorem finiteOrder : FiniteGeometricOuterOrder (twist F) := by
  refine ⟨2, by decide, 1, ?_⟩
  apply Iso.ext
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  change (𝟙 (b.obj (torus F)) ≫ b.map (inverseMap F)) ≫ b.map (inverseMap F) = _
  rw [Category.id_comp, ← Functor.map_comp, innerIso_one_hom, inverseMap_sq, b.map_id]

variable {F}

theorem adjoint_eq (p : rationalPoints (torus F)) : adjointAt (twist F) p = twist F := by
  apply Iso.ext
  apply hom_ext_points
  intro T x
  change x ≫ (inverseMap F).hom.hom ≫ _ = x ≫ (inverseMap F).hom.hom
  rw [← Category.assoc, comp_innerIso_hom, mul_comm, inv_mul_cancel_left]

/-- Scalar coordinate of a rational point. -/
def scalar : rationalPoints (torus F) ≃* Fˣ := Gm.affinePointsEquiv (𝟙 _)

theorem scalar_twist (x : rationalPoints (torus F)) :
    scalar (rationalPoints.mapEquiv (twist F) x) = (scalar x)⁻¹ := by
  rw [← map_inv]
  exact congrArg scalar (comp_inverseMap F x)

theorem scalar_conj (x p : rationalPoints (torus F)) :
    scalar ((rationalTwist (twist F)).conj x p) = (space F).conj (scalar x) (scalar p) := by
  change scalar (x⁻¹ * p * rationalPoints.mapEquiv (twist F) x) = _
  rw [map_mul, map_mul, map_inv, scalar_twist]
  rfl

theorem rational_conjugate_iff (p q : rationalPoints (torus F)) :
    (rationalTwist (twist F)).IsConjugate ⊤ p q ↔ cls (scalar p) = cls (scalar q) := by
  rw [← conjugate_iff]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨scalar x, Subgroup.mem_top _, (scalar_conj x p).symm⟩
  · rintro ⟨x, -, hx⟩
    refine ⟨scalar.symm x, Subgroup.mem_top _, scalar.injective ?_⟩
    rw [scalar_conj, MulEquiv.apply_symm_apply, hx]

/-- Identify the full stabilizer on rational points with the scalar stabilizer. -/
def stabilizerEquiv (p : rationalPoints (torus F)) :
    (rationalTwist (twist F)).centralizer p ≃* (space F).centralizer (scalar p) :=
  (scalar.subgroupMap _).trans (MulEquiv.subgroupCongr (by
    ext x
    change (∃ y, (rationalTwist (twist F)).conj y p = p ∧ scalar y = x) ↔
      (space F).conj x (scalar p) = scalar p
    obtain ⟨z, rfl⟩ := scalar.surjective x
    simp only [scalar.injective.eq_iff, exists_eq_right, ← scalar_conj]))

theorem rational_centralizer_card [CharZero F] (p : rationalPoints (torus F)) :
    Nat.card ((rationalTwist (twist F)).centralizer p) = 2 :=
  (Nat.card_congr (stabilizerEquiv p).toEquiv).trans (centralizer_card (scalar p))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The rational chart with the canonical rational-point topology. -/
def scalarHomeomorph : rationalPoints (torus F) ≃ₜ* Fˣ where
  toMulEquiv := scalar
  continuous_invFun := Gm.continuous_affinePointsEquiv_symm_rational
  continuous_toFun := by
    convert continuous_rationalCharacterEval (torus F) (Additive.ofMul (𝟙 (torus F))) using 1
    funext x
    change scalar x = scalar (x ≫ 𝟙 (torus F).X)
    rw [Category.comp_id]

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
