import Langlands.Global.SimilitudeAdelicNormMultiplierHasse
import Langlands.Global.SimilitudeNormMultiplierHom
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # The norm-multiplier map on affine points and rational lifting -/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry Opposite NumberField Algebra
open scoped CategoryTheory.MonObj

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme Langlands.GroupScheme.SU3Root
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {k F E : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [IsQuadraticExtension F E] [Algebra.IsSeparable F E]

section Target

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

private def restrictedNormMultiplierTargetCongr (e : R ≃ₐ[k] S) (n : ℕ) :
    restrictedNormMultiplierTarget k F E R n ≃* restrictedNormMultiplierTarget k F E S n where
  toFun := restrictedNormMultiplierTargetMap e.toAlgHom n
  invFun := restrictedNormMultiplierTargetMap e.symm.toAlgHom n
  left_inv x := by
    change ((restrictedNormMultiplierTargetMap e.symm.toAlgHom n).comp
        (restrictedNormMultiplierTargetMap e.toAlgHom n)) x = x
    rw [← restrictedNormMultiplierTargetMap_comp,
      show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k R from AlgHom.ext e.symm_apply_apply,
      restrictedNormMultiplierTargetMap_id]
    rfl
  right_inv x := by
    change ((restrictedNormMultiplierTargetMap e.toAlgHom n).comp
        (restrictedNormMultiplierTargetMap e.symm.toAlgHom n)) x = x
    rw [← restrictedNormMultiplierTargetMap_comp,
      show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k S from AlgHom.ext e.apply_symm_apply,
      restrictedNormMultiplierTargetMap_id]
    rfl
  map_mul' := (restrictedNormMultiplierTargetMap e.toAlgHom n).map_mul

end Target

variable [FiniteDimensional k F] [FiniteDimensional F E]

local notation "Base" => CommRingCat.of k
local notation "J" n:max => restrictedNormMultiplierGroupScheme k F E n

/-- Affine test points of the target are norm and multiplier pairs in the original coefficient
algebra. -/
def restrictedNormMultiplierAffinePointsEquiv (n : ℕ) (S : CommAlgCat Base) :
    (J(n)).affinePoints S ≃* restrictedNormMultiplierTarget k F E S n :=
  (restrictedNormMultiplierPointsEquiv k F E n ((algSpec Base).obj (op S))).trans
    (restrictedNormMultiplierTargetCongr (Corepresented.affineSectionsAlgEquiv S) n)

set_option maxHeartbeats 1000000 in
/-- The affine comparison commutes with the map on norm and multiplier values. -/
theorem restrictedNormMultiplierAffinePointsEquiv_naturality (n : ℕ)
    {S S' : CommAlgCat Base} (a : S ⟶ S') (x : (J(n)).affinePoints S) :
    restrictedNormMultiplierAffinePointsEquiv n S' ((J(n)).affinePointMap a x) =
      restrictedNormMultiplierTargetMap a.hom n (restrictedNormMultiplierAffinePointsEquiv n S x) := by
  let T := (algSpec Base).obj (op S)
  let T' := (algSpec Base).obj (op S')
  let t := (algSpec Base).map a.op
  let r := ((algΓ Base).map t).unop
  let e := Corepresented.affineSectionsIso S
  let e' := Corepresented.affineSectionsIso S'
  have hr : r ≫ e'.hom = e.hom ≫ a := by
    have h : e.inv ≫ r = a ≫ e'.inv := Corepresented.affineSectionsIso_inv_naturality a
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (fun p => e.hom ≫ p ≫ e'.hom) h
  have ha : e'.hom.hom.comp r.hom = a.hom.comp e.hom.hom := congrArg CommAlgCat.Hom.hom hr
  change restrictedNormMultiplierTargetMap e'.hom.hom n
      (restrictedNormMultiplierPointsEquiv k F E n T' (t ≫ x)) =
    restrictedNormMultiplierTargetMap a.hom n
      (restrictedNormMultiplierTargetMap e.hom.hom n
        (restrictedNormMultiplierPointsEquiv k F E n T x))
  rw [restrictedNormMultiplierPointsEquiv_naturality]
  simpa only [restrictedNormMultiplierTargetMap_comp, MonoidHom.comp_apply] using
    congrArg (fun f => restrictedNormMultiplierTargetMap f n
      (restrictedNormMultiplierPointsEquiv k F E n T x)) ha

section Similitudes

variable {B : Type u} [Ring B] [Algebra k B] [Algebra F B] [Algebra E B]
  [IsScalarTower k F B] [IsScalarTower F E B] [FiniteDimensional E B] [Algebra.IsCentral E B]
  [IsSimpleRing B] {κ : Type u} [Fintype κ] (b : Module.Basis κ k B)
  (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

local notation "n" => reducedDegree E B
local notation "G" => groupScheme b σ
local notation "f" => restrictedNormMultiplierHom b σ τ h hτ

set_option maxHeartbeats 1200000 in
/-- The scheme map on affine points is the reduced norm and multiplier on coefficient points. -/
theorem restrictedNormMultiplierHom_affinePoints (S : CommAlgCat Base) (x : (G).affinePoints S) :
    restrictedNormMultiplierAffinePointsEquiv n S ((G).affinePointsTarget f S x) =
      restrictedNormMultiplierMap S σ τ h hτ (affinePointsEquiv b σ S x) := by
  let T := (algSpec Base).obj (op S)
  let e := Corepresented.affineSectionsIso S
  have he := @Corepresented.map_affineSectionsIso_pointsEquiv Base
    σ.similitudeFunctor (σ.similitudeCoordinateAlgebra b) (σ.similitudeCorepresentableBy b) S x
  change σ.pointsMap e.hom.hom (pointsEquiv b σ T x) = affinePointsEquiv b σ S x at he
  change restrictedNormMultiplierTargetMap e.hom.hom n
    (restrictedNormMultiplierPointsEquiv k F E n T (x ≫ (f).hom.hom)) = _
  rw [restrictedNormMultiplierHom_points]
  exact (restrictedNormMultiplierMap_naturality σ τ h hτ e.hom.hom _).symm.trans
    (congrArg (restrictedNormMultiplierMap S σ τ h hτ) he)

open Langlands.Global

variable [NumberField k] [NumberField F]

set_option maxHeartbeats 1600000 in
/-- A rational point of the norm-multiplier target that lifts adelically also lifts rationally. -/
theorem exists_restrictedNormMultiplierHom_rational_of_adelic
    (d : RationalGroupPoints k (J(n))) (g : AdelicGroupPoints k G)
    (hg : AdelicGroupPoints.map k G (J(n)) f g = AdelicGroupPoints.rational k (J(n)) d) :
    ∃ x : RationalGroupPoints k G,
      (G).affinePointsTarget f (CommAlgCat.of k k) x = d := by
  let S := CommAlgCat.of k (Adeles k)
  let S₀ := CommAlgCat.of k k
  let a := CommAlgCat.ofHom (Algebra.ofId k (Adeles k))
  let e := restrictedNormMultiplierAffinePointsEquiv (F := F) (E := E) n S₀
  have hg' := congrArg (restrictedNormMultiplierAffinePointsEquiv (F := F) (E := E) n S) hg
  change restrictedNormMultiplierAffinePointsEquiv n S ((G).affinePointsTarget f S g) =
    restrictedNormMultiplierAffinePointsEquiv n S ((J(n)).affinePointMap a d) at hg'
  rw [restrictedNormMultiplierHom_affinePoints, restrictedNormMultiplierAffinePointsEquiv_naturality]
    at hg'
  obtain ⟨x, hx⟩ := exists_restrictedNormMultiplier_of_adelic σ τ h hτ
    (e d) (affinePointsEquiv b σ S g) hg'
  refine ⟨(affinePointsEquiv b σ S₀).symm x, e.injective ?_⟩
  change restrictedNormMultiplierAffinePointsEquiv n S₀
    ((G).affinePointsTarget f S₀ ((affinePointsEquiv b σ S₀).symm x)) = e d
  rw [restrictedNormMultiplierHom_affinePoints, MulEquiv.apply_symm_apply]
  exact hx

end Similitudes

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints Langlands.Global Langlands.GroupScheme.SU3Root
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

local notation "D" => σ.rationalNormMultiplierGroupScheme hσ
local notation "G" => SchemeModel.groupScheme b σ
local notation "f" => σ.rationalNormMultiplierHom b hσ

/-- The rational norm-multiplier morphism lifts a rational value if it lifts adelically. -/
theorem exists_rationalNormMultiplierHom_lift_of_adelic
    (d : RationalGroupPoints ℚ D) (g : AdelicGroupPoints ℚ G)
    (hg : AdelicGroupPoints.map ℚ G D f g = AdelicGroupPoints.rational ℚ D d) :
    ∃ x : RationalGroupPoints ℚ G, (G).affinePointsTarget f (CommAlgCat.of ℚ ℚ) x = d := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact exists_restrictedNormMultiplierHom_rational_of_adelic b σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) d g hg

local notation "G'" a:max ha:max => SchemeModel.groupScheme b (σ.hermitianTwist a ha)
local notation "f'" a:max ha:max => σ.rationalTwistNormMultiplierHom b hσ a ha

/-- The same rational lifting property holds for the twisted morphism to the common target. -/
theorem exists_rationalTwistNormMultiplierHom_lift_of_adelic (a : Bˣ) (ha : σ (a : B) = a)
    (d : RationalGroupPoints ℚ D) (g : AdelicGroupPoints ℚ (G' a ha))
    (hg : AdelicGroupPoints.map ℚ (G' a ha) D (f' a ha) g = AdelicGroupPoints.rational ℚ D d) :
    ∃ x : RationalGroupPoints ℚ (G' a ha),
      (G' a ha).affinePointsTarget (f' a ha) (CommAlgCat.of ℚ ℚ) x = d := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact exists_restrictedNormMultiplierHom_rational_of_adelic b (σ.hermitianTwist a ha)
    (σ.overRationalFixedCenter.adjoint a ha) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ)) d g hg

end Langlands.Shimura.AlgebraInvolution
