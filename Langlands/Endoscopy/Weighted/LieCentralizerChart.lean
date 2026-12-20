import Langlands.Endoscopy.Weighted.LieEnlargedPoints
import Langlands.Endoscopy.Weighted.LieInertiaData
import Langlands.Geometry.Building.Kottwitz.TorusCocharacterTower
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Mathlib.LinearAlgebra.Contraction

/-! # Character coordinates on the geometric points of a split centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Nonstandard LieLatticePoints Multiplicative
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u i j

section
variable (D : BasedDatum) (K : Type u) [Field K]

private def intHom : (D.X →ₗ[ℤ] Additive Kˣ) ≃+ (D.X →+ Additive Kˣ) where
  toFun := LinearMap.toAddMonoidHom
  invFun := AddMonoidHom.toIntLinearMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Contraction with the perfect root datum pairing in torus point coordinates. -/
def liePointContraction : (Additive Kˣ ⊗[ℤ] D.Y) ≃+ Additive (Multiplicative D.X →* Kˣ) :=
  (TensorProduct.comm ℤ (Additive Kˣ) D.Y).toAddEquiv.trans <|
    (TensorProduct.congr D.datum.flip.toPerfPair (LinearEquiv.refl ℤ (Additive Kˣ))).toAddEquiv.trans <|
      (dualTensorHomEquiv ℤ D.X (Additive Kˣ)).toAddEquiv.trans <|
        (intHom D K).trans AddMonoidHom.toMultiplicativeLeftAddEquiv

theorem liePointContraction_apply (z : Additive Kˣ) (y : D.Y) (x : D.X) :
    (liePointContraction D K (z ⊗ₜ[ℤ] y)).toMul (ofAdd x) = z.toMul ^ D.datum.toLinearMap x y := rfl

end

namespace LieTorusTwist

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  {D : BasedDatum.{i,j,j}} (A : LieTorusTwist D (E ≃ₐ[F] E))

/-- Restriction to the finite splitting field. -/
abbrev galoisMap (F E K : Type u) [Field F] [Field E] [Algebra F E] [IsGalois F E]
    [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    (K ≃ₐ[F] K) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E

private def changeScalars :
    (Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (baseChanged F K T)) ≃+
    (Additive Kˣ ⊗[ℤ] cocharacterLattice (baseChanged F K T)) := by
  letI : TensorProduct.CompatibleSMul ℤ (ULift.{u} ℤ) (Additive Kˣ)
      (cocharacterLattice (baseChanged F K T)) :=
    ⟨fun n z y => TensorProduct.smul_tmul n.down z y⟩
  exact (TensorProduct.equivOfCompatibleSMul ℤ (ULift.{u} ℤ) ℤ _ _).toAddEquiv

variable (hK : IsSplitTorus (baseChanged F K T).toGrp)
  (e : D.Y ≃+ cocharacterLattice (baseChanged F K T))

/-- From the geometric cocharacter identification to the torus chart using
actual coefficient points. -/
def chart : affinePoints T.toGrp (CommAlgCat.of F K) ≃* LieLatticePoints (galoisMap F E K) K A.weights :=
  ((coefficientPointEquiv F K T hK).symm.toAddEquiv.trans <|
    (changeScalars T).trans <|
      (TensorProduct.congr (LinearEquiv.refl ℤ (Additive Kˣ)) e.symm.toIntLinearEquiv).toAddEquiv.trans
        (liePointContraction D K)).toMultiplicative.trans (coords _ _ _).symm

theorem chart_tmul (z : Additive Kˣ) (y : D.Y) (x : D.X) :
    coords (galoisMap F E K) K A.weights (A.chart T hK e
      (coefficientEvaluation F K T (z ⊗ₜ[ULift.{u} ℤ] e y)).toMul) (ofAdd x) =
      z.toMul ^ D.datum.toLinearMap x y := by
  rw [← coefficientPointEquiv_apply F K T hK]
  change (liePointContraction D K (TensorProduct.congr (LinearEquiv.refl ℤ (Additive Kˣ))
    e.symm.toIntLinearEquiv (changeScalars T ((coefficientPointEquiv F K T hK).symm
    ((coefficientPointEquiv F K T hK) (z ⊗ₜ[ULift.{u} ℤ] e y)))))).toMul _ = _
  rw [LinearEquiv.symm_apply_apply]
  change (liePointContraction D K (z ⊗ₜ[ℤ] e.symm (e y))).toMul (ofAdd x) = _
  rw [AddEquiv.symm_apply_apply, liePointContraction_apply]

theorem chart_smul
    (he : ∀ (τ : K ≃ₐ[F] K) y, e (A.original (τ.restrictNormal E) y) =
      (latticeRepresentation F K T).ρ τ (e y))
    (τ : K ≃ₐ[F] K) (a : affinePoints T.toGrp (CommAlgCat.of F K)) :
    A.chart T hK e (τ • a) = τ • A.chart T hK e a := by
  obtain ⟨t, ht⟩ := (coefficientPointEquiv F K T hK).surjective (Additive.ofMul a)
  rw [coefficientPointEquiv_apply] at ht
  rw [← show (coefficientEvaluation F K T t).toMul = a from congrArg Additive.toMul ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add t s ht hs =>
    rw [map_add, toMul_add, smul_mul', map_mul, map_mul, smul_mul', ht, hs]
  | tmul z v =>
    obtain ⟨y, rfl⟩ := e.surjective v
    have hg := congrArg Additive.toMul (coefficientEvaluation_galois_tmul F K T τ z (e y))
    change (coefficientEvaluation F K T (Additive.ofMul (Units.map τ.toMonoidHom z.toMul)
      ⊗ₜ[ULift.{u} ℤ] (latticeRepresentation F K T).ρ τ (e y))).toMul =
        τ • (coefficientEvaluation F K T (z ⊗ₜ[ULift.{u} ℤ] e y)).toMul at hg
    rw [← hg, ← he]
    apply (coords _ _ A.weights).injective
    apply MonoidHom.ext
    intro x
    obtain ⟨x, rfl⟩ := ofAdd.surjective x
    rw [chart_tmul, coords_smul, chart_tmul]
    change (τ • z.toMul) ^ D.datum.toLinearMap x
      ((A.torus (τ.restrictNormal E)⁻¹).coweightEquiv y) =
        τ • z.toMul ^ D.datum.toLinearMap
          ((A.torus (τ.restrictNormal E)⁻¹).weightEquiv x) y
    rw [RootPairing.Equiv.toLinearMap_weightEquiv]
    exact (map_zpow (MulDistribMulAction.toMulEquiv Kˣ τ) z.toMul _).symm

variable (hE : IsSplitTorus (baseChanged F E T).toGrp)
  (ident : D.Y ≃+ latticeRepresentation F E T)

/-- Identify the cocharacters after extending the splitting field. -/
def extendIdentification (K : Type u) [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] : D.Y ≃+ cocharacterLattice (baseChanged F K T) :=
  ident.trans (AddEquiv.ofBijective (cocharacterLattice.towerExtension F E K T)
    (cocharacterLattice.towerExtension_bijective F E K T hE))

theorem chart_extend_smul
    (hident : ∀ g y, ident (A.original g y) = (latticeRepresentation F E T).ρ g (ident y))
    (τ : K ≃ₐ[F] K) (a : affinePoints T.toGrp (CommAlgCat.of F K)) :
    A.chart T hK (extendIdentification T hE ident K) (τ • a) =
      τ • A.chart T hK (extendIdentification T hE ident K) a := by
  apply chart_smul
  intro σ y
  change cocharacterLattice.towerExtension F E K T (ident (A.original _ y)) = _
  rw [hident]
  exact cocharacterLattice.towerExtension_galois F E K T hE (σ.restrictNormal E) σ
    (fun z => (σ.restrictNormal_commutes E z).symm) (ident y)

omit [IsGalois F E] in
open StarActionFiniteStage in
private theorem tower_eq (ν : cocharacterLattice (baseChanged F E T)) :
    Geometry.Building.Kottwitz.extendGeometricCocharacters F E K T ν =
      cocharacterLattice.towerExtension F E K T ν := by
  let b := algebraBaseMap F E
  let j := algebraBaseMap E K
  let c := algebraBaseMap F K
  let i := towerIsoOf b j T c Lie.algebraBaseMap_tower
  apply Additive.toMul.injective
  change _ = CommGroupScheme.groupHom (cocharacterLattice.baseChange j (baseChanged F E T) ν) ≫
    CommGroupScheme.groupHom i.inv
  unfold i
  rw [cocharacterLattice.groupHom_towerIsoOf_inv]
  rfl

theorem chart_extend_tmul (z : Additive Eˣ) (y : D.Y) (x : D.X) :
    coords (galoisMap F E K) K A.weights (A.chart T hK (extendIdentification T hE ident K)
      (GaloisPoint.relativeExtend F E K T.toGrp
        (coefficientEvaluation F E T (z ⊗ₜ[ULift.{u} ℤ] ident y)).toMul)) (ofAdd x) =
      (Units.map (algebraMap E K).toMonoidHom z.toMul) ^ D.datum.toLinearMap x y := by
  have h := Geometry.Building.Kottwitz.relativeExtend_coefficientEvaluation_tmul F E K T z (ident y)
  rw [tower_eq T (K := K) (E := E) (ident y)] at h
  rw [h]
  exact A.chart_tmul T hK (extendIdentification T hE ident K)
    (Additive.ofMul (Units.map (algebraMap E K).toMonoidHom z.toMul)) y x

end LieTorusTwist
end Langlands.Endoscopy.Weighted
