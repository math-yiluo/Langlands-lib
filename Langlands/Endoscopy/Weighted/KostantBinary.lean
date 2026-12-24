import Langlands.Endoscopy.Weighted.IntegralRootParameters
import Langlands.GroupScheme.Reductive.LinkedRootSpecialLinearHom

/-! # The binary special linear homomorphism of a Kostant pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.SpecialLinear.BinaryPresentation GroupScheme.SplitExistence
open Geometry.Building.SplitIntegralPinning RankOneRootCellRelation LinkedRootParametrization
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace KostantRootMaps
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
    (r : KostantRootMaps p c) (a : p.base.support)

private theorem pairing : latticePairing p.torus (p.rootDatum.root a) (p.rootDatum.coroot a) = 2 := by
  rw [← p.isRootDatum.1]
  exact p.rootDatum.root_coroot_two a

/-- The defining identities of the binary big cell follow from equivariance
and the all-test rank-one relation in the two chosen coordinates. -/
def binaryRelations : BigCellRelations k (rationalPoints G) where
  x := fieldRootPoint (r.pos a)
  y := fieldRootPoint (r.neg a)
  h := cocharacterPoint p.inclusion (p.rootDatum.coroot a)
  x_add := fieldRootPoint_add _
  y_add := fieldRootPoint_add _
  conj_x u t := by
    let Z := Over.mk (𝟙 (Spec (CommRingCat.of k)))
    let v := Units.map (secMap k).toMonoidHom u
    have h := r.pos_weight a Z ((Gm.pointsEquiv _ Z).symm v ≫
      (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom) (secMap k t)
    rw [charValue_eq_cu, cu_cocharacterAt, pairing a, zpow_two, Units.val_mul] at h
    simp only [Category.assoc] at h
    simp only [fieldRootPoint, map_mul, sq]
    exact h
  conj_y u t := by
    let Z := Over.mk (𝟙 (Spec (CommRingCat.of k)))
    let v := Units.map (secMap k).toMonoidHom u
    have h := r.neg_weight a Z ((Gm.pointsEquiv _ Z).symm v ≫
      (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom) (secMap k t)
    rw [charValue_eq_cu, cu_neg, cu_cocharacterAt, pairing a, zpow_two, mul_inv,
      Units.val_mul] at h
    simp only [Category.assoc] at h
    simp only [fieldRootPoint, map_mul, sq, ← Units.val_inv_eq_inv_val]
    exact h
  rel t b u hu := by
    let Z := Over.mk (𝟙 (Spec (CommRingCat.of k)))
    exact r.relation a Z (gpt (secMap k t)) (gpt (secMap k b))
      (gpt (secMap k ((u : k)⁻¹ * t))) (gpt (secMap k ((u : k)⁻¹ * b)))
      (Units.map (secMap k).toMonoidHom u) (by simp [hu])
      (by simp [Units.val_inv_eq_inv_val]) (by simp [Units.val_inv_eq_inv_val])

variable [Infinite k]

/-- The group homomorphism associated to the chosen pair of root maps. -/
def binary : Matrix.SpecialLinearGroup (Fin 2) k →* rationalPoints G :=
  (r.binaryRelations a).lift exists_ne_ne_of_infinite

theorem binary_upper (t : k) : r.binary a (sl2Upper t) = fieldRootPoint (r.pos a) t := by
  have he : sl2Upper t = upper t := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Upper, Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
  rw [he, binary, BigCellRelations.lift_upper]
  rfl

theorem binary_lower (t : k) : r.binary a (sl2Lower t) = fieldRootPoint (r.neg a) t := by
  have he : sl2Lower t = lower t := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Lower, Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
  rw [he, binary, BigCellRelations.lift_lower]
  rfl

theorem binary_diag (t : kˣ) : r.binary a (sl2Diag t) =
    cocharacterPoint p.inclusion (p.rootDatum.coroot a) t := by
  have he : sl2Diag t = diag t := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Diag, SpecialLinear.Root.contractingMatrix]
  rw [he, binary, BigCellRelations.lift_diag]
  rfl

end KostantRootMaps

namespace Facet.TestPinning
open GeometricLie
attribute [local instance] affineBaseChange

variable {D : BasedDatum} {S : Set D.I}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {C : LocalLevi π ρ S} (A : TestPinning C)
local notation "K" => SeparableClosure F

/-- A simple root homomorphism on geometric points of the original group. -/
def simpleHom (j : A.p.base.support) : Matrix.SpecialLinearGroup (Fin 2) K →* Points K C.G :=
  (overField K C.G).toMonoidHom.comp (A.m.binary j)

theorem simpleHom_integral (hC : C.Integral) (h₂ : (2 : K) ≠ 0) (j : A.p.base.support) :
    IntegralDirection C.B (fun t => A.simpleHom j (sl2Upper t)) ∧
    IntegralDirection C.B (fun t => A.simpleHom j (sl2Lower t)) := by
  simp only [simpleHom, MonoidHom.comp_apply, KostantRootMaps.binary_upper,
    KostantRootMaps.binary_lower, MulEquiv.coe_toMonoidHom]
  exact A.integralDirections hC h₂ j

theorem simpleHom_diag (j : A.p.base.support) (t : Kˣ) :
    A.simpleHom j (sl2Diag t) = overField K C.G
      (cocharacterPoint A.p.toSplitPinning.inclusion (A.p.rootDatum.coroot j) t) := by
  rw [simpleHom, MonoidHom.comp_apply, KostantRootMaps.binary_diag]
  rfl

end Facet.TestPinning
end Langlands.Endoscopy.Weighted
