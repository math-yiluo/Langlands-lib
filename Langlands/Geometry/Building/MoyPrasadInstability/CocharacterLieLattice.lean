import Langlands.Geometry.Building.MoyPrasadInstability.IntegralCocharacter
import Langlands.Geometry.Building.MoyPrasadInstability.GenericWeights
import Langlands.Geometry.Building.KPMoyPrasadGradedLieCoordinates
import Langlands.GroupScheme.Lie.CocharacterGrading

/-! # Integral cocharacter tangents in the depth-zero lattice -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.GroupScheme

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- The tangent at the identity of the multiplicative group over a ring, with
coefficient one over the test algebra. -/
def Lie.gmUnitTangent : lieKernel (Gm (Spec (CommRingCat.of R))).toGrp A :=
  ⟨(Gm.affineUnitsEquiv (CommRingCat.of R) (CommAlgCat.of R (DualNumber A))).symm
    (splitTorus.infinitesimalUnit A 1), by
    apply (Gm.affineUnitsEquiv (CommRingCat.of R) (CommAlgCat.of R A)).injective
    change Gm.affineUnitsEquiv (CommRingCat.of R) (CommAlgCat.of R A)
        (GroupScheme.affinePointMap _
          (CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A A)) _) = _
    rw [Gm.affineUnitsEquiv_naturality, MulEquiv.apply_symm_apply, map_one]
    apply Units.ext
    rfl⟩

variable {A} {B : Type u} [CommRing B] [Algebra R B]

theorem Lie.gmUnitTangent_map (j : A →ₐ[R] B) :
    lieKernelMap _ j (Lie.gmUnitTangent R A) = Lie.gmUnitTangent R B := by
  apply Subtype.ext
  apply (Gm.affineUnitsEquiv (CommRingCat.of R) (CommAlgCat.of R (DualNumber B))).injective
  rw [lieKernelMap_val]
  refine (Gm.affineUnitsEquiv_naturality (CommRingCat.of R)
    (CommAlgCat.ofHom (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) j))
    (Lie.gmUnitTangent R A).val).trans ?_
  dsimp only [Lie.gmUnitTangent]
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  apply Units.ext
  change (⟨j 1, j 1⟩ : DualNumber B) = ⟨1, 1⟩
  rw [map_one]

variable (K : Type u) [Field K] [Algebra R K]

theorem Lie.cocharacterLieVector_baseChange
    {H : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom H.X.hom]
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ H) :
    Lie.kernelBaseChangeLinearEquiv R K H K
      (Lie.cocharacterLieVector (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ)) =
        Additive.ofMul (Lie.targetMap χ K (Lie.gmUnitTangent R K)) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change Lie.affineBaseChangeEquiv R K H (DualNumber K)
    ((Lie.gmInfinitesimal (k := K) 1).val ≫
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ).hom.hom) =
      (Lie.gmUnitTangent R K).val ≫ χ.hom.hom
  rw [IntegralModel.affineBaseChangeEquiv_cocharacter]
  congr 1
  have h := IntegralModel.characterValue_powerHom_pullback (R := R) 1
    (Lie.gmInfinitesimal (k := K) 1).val
  simp only [Lie.characterValue, Gm.powerHom_apply, Gm.comp_zsmul_id, zpow_one] at h
  apply (Gm.affineUnitsEquiv (CommRingCat.of R) (CommAlgCat.of R (DualNumber K))).injective
  exact h.trans ((Lie.gmInfinitesimal_value (1 : K)).trans
    (MulEquiv.apply_symm_apply _ _).symm)

variable {R K} [IsDomain R] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

/-- The generic tangent of an integral cocharacter is represented in the model Lie module. -/
theorem IntegralModel.lieMap_cocharacter (M : IntegralModel R K G)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) :
    M.lieMap (Additive.ofMul (Lie.targetMap χ R (Lie.gmUnitTangent R R))) =
      (GenericLie.equiv R G).symm (Lie.cocharacterLieVector
        (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)) := by
  have he := Lie.cocharacterLieVector_baseChange R K χ
  change (GenericLie.equiv R G).symm (Lie.targetMapLinear M.genericIso.hom K
    ((Lie.kernelBaseChangeLinearEquiv R K M.group K).symm (Additive.ofMul
      (lieKernelMap M.group (Algebra.ofId R K) (Lie.targetMap χ R (Lie.gmUnitTangent R R)))))) = _
  rw [lieKernelMap_target, Lie.gmUnitTangent_map, ← he, LinearEquiv.symm_apply_apply]
  apply congrArg (GenericLie.equiv R G).symm
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.assoc _ _ _

end Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Every integral cocharacter of the apartment torus gives a Lie vector in the
Moy–Prasad lattice at depth zero at every point of the apartment. -/
theorem cocharacterLieVector_mem_zero (P : ParahoricBuildingData G)
    (hG : MoyPrasadModelStatement.{u}) (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (ν : cocharacterLattice P.S) :
    (GenericLie.equiv 𝒪[F] G).symm
      (Lie.cocharacterLieVector (CommGroupScheme.groupHom ν ≫ P.i)) ∈
      (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal x 0 := by
  let M := P.moyPrasadModel hG hP h x 0
  obtain ⟨χ, hχ⟩ := P.exists_moyPrasadModelCocharacter hG hP h x ν
  rw [← hχ, ← M.lieMap_cocharacter]
  exact (P.moyPrasadLieFiltrationEquiv hG hZ hU hOrder hP h x 0 _).property

end Langlands.Geometry.Building.ParahoricBuildingData
