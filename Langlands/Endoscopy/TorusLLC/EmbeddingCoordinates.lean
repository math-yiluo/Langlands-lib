import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.GroupScheme.Torus.WeilRestrictionGaloisPoints
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # Change of source field in the coordinates of a Weil restriction -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Algebra.SeparableTensor

namespace Langlands.Endoscopy.TorusLLC

open GroupScheme GroupScheme.WeilGm Cover

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  [FiniteDimensional F K] [FiniteDimensional F L]

local notation "baseRing" => CommRingCat.of F
local notation "Ω" => AlgebraicClosure F

/-- The units of a finite extension, read on affine points of its Weil restriction. -/
def extensionPointsEquiv (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] :
    TorusPoints F (commGroupScheme (CommRingCat.of F) K) ≃* Kˣ :=
  (affineUnitsEquiv (CommRingCat.of F) K (CommAlgCat.of F F)).trans
    (Units.mapEquiv (Algebra.TensorProduct.rid F F K).toMulEquiv)

variable (e : K ≃ₐ[F] L)

private theorem affineUnitsEquiv_congr (R : CommAlgCat baseRing)
    (x : (groupScheme baseRing K).affinePoints R) :
    affineUnitsEquiv baseRing L R (x ≫ (congrIso (A := baseRing) e).hom.hom.hom) =
      tensorUnitsEquiv (A := baseRing) e R (affineUnitsEquiv baseRing K R x) := by
  let c := (Corepresented.affineSectionsIso (R := baseRing) R).hom.hom
  have h (B : Type) [Field B] [Algebra F B] [FiniteDimensional F B]
      (y : (groupScheme baseRing B).affinePoints R) :
      affineUnitsEquiv baseRing B R y =
        Units.map (Algebra.TensorProduct.lTensor (S := B) B c).toMonoidHom
          (pointsEquiv baseRing B ((algSpec baseRing).obj (op R)) y) :=
    (Corepresented.map_affineSectionsIso_pointsEquiv (functor baseRing B) (corepresentableBy baseRing B) R y).symm
  rw [h L, h K, congrIso_hom_points]
  exact (tensorUnitsEquiv_naturality (A := baseRing) e c _).symm

variable [TopologicalSpace F]

theorem extensionPointsEquiv_congr (x : TorusPoints F (commGroupScheme baseRing K)) :
    extensionPointsEquiv F L (pointsHom (commCongrIso (A := baseRing) e).hom x) =
      Units.mapEquiv e.toMulEquiv (extensionPointsEquiv F K x) := by
  change Units.mapEquiv (Algebra.TensorProduct.rid F F L).toMulEquiv
    (affineUnitsEquiv baseRing L (CommAlgCat.of F F) (x ≫ (congrIso (A := baseRing) e).hom.hom.hom)) = _
  rw [affineUnitsEquiv_congr]
  apply Units.ext
  suffices h : ∀ z : K ⊗[F] F,
      Algebra.TensorProduct.rid F F L (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := F) (A₁ := F)) z) =
        e (Algebra.TensorProduct.rid F F K z) from h _
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [TopologicalSpace F] [FiniteDimensional F K] [FiniteDimensional F L] in
private theorem coordinate_congr {R : Type} [CommRing R] [Algebra F R]
    (c : Ω →ₐ[F] R) (τ : L →ₐ[F] Ω) (x : (K ⊗[F] R)ˣ) :
    Units.map (tensorCoordinate c τ).toMonoidHom (tensorUnitsEquiv (A := baseRing) e R x) =
      Units.map (tensorCoordinate c (τ.comp e.toAlgHom)).toMonoidHom x := by
  apply Units.ext
  suffices h : ∀ z : K ⊗[F] R,
      tensorCoordinate c τ (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := F) (A₁ := R)) z) =
        tensorCoordinate c (τ.comp e.toAlgHom) z from h x.val
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable [CharZero F]

/-- The cocharacter selecting the factor of an embedding in the split Weil restriction. -/
def embeddingCocharacter (j : K →ₐ[F] Ω) :
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj
      (commGroupScheme baseRing K)) :=
  (separableEmbeddingCocharacterEquiv F K Ω (separable_minpoly_splits F K Ω)).symm
    (letI := Classical.decEq (K →ₐ[F] Ω); Pi.single j 1)

omit [TopologicalSpace F] in
theorem embeddingCocharacter_congr (j : L →ₐ[F] Ω) :
    torusLatticeHom F Ω (commCongrIso (A := baseRing) e).hom
      (embeddingCocharacter (j.comp e.toAlgHom)) = embeddingCocharacter j := by
  classical
  apply cocharacterLattice.ext_points
  intro T x
  let hK := embeddingEvaluationStatement F K Ω (separable_minpoly_splits F K Ω)
  let hL := embeddingEvaluationStatement F L Ω (separable_minpoly_splits F L Ω)
  apply (embeddingPointsEquiv F L Ω hL T).injective
  funext τ
  let y := x ≫ (CommGroupScheme.groupHom (embeddingCocharacter (j.comp e.toAlgHom))).hom.hom
  have he : embeddingPointsEquiv F L Ω hL T
      (y ≫ ((GroupScheme.baseChange (algebraBaseMap F Ω)).map
        (congrIso (A := baseRing) e).hom).hom.hom) τ =
      embeddingPointsEquiv F K Ω hK T y (τ.comp e.toAlgHom) := by
    rw [embeddingPointsEquiv_apply, embeddingPointsEquiv_apply,
      GroupScheme.baseChangePointsEquiv_comp, congrIso_hom_points]
    exact coordinate_congr e _ _ _
  change embeddingPointsEquiv F L Ω hL T (x ≫ (_ ≫ _)) τ = _
  rw [← Category.assoc]
  refine he.trans ?_
  unfold y embeddingCocharacter separableEmbeddingCocharacterEquiv
  rw [embeddingCocharacterEquiv_symm_points, embeddingCocharacterEquiv_symm_points]
  have hi : τ.comp e.toAlgHom = j.comp e.toAlgHom ↔ τ = j := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    exact DFunLike.congr_fun h b
  simp only [Pi.single_apply, hi]

end Langlands.Endoscopy.TorusLLC
