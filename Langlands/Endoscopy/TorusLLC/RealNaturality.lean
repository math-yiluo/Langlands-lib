import Langlands.Endoscopy.TorusLLC.RealOrdinary
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Naturality of the real torus correspondence -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality Multiplicative
open Weil.Archimedean.RealWeil
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Ω" => AlgebraicClosure ℝ
local notation "q" => MW.realWeilProjection
local notation "σ" => MW.realWeilProjection j
local notation "B" => CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)

private local instance : FiniteDimensional ℝ Ω := Module.Finite.equiv realClosureEquiv.toLinearEquiv
private local instance : TopologicalSpace Ω := moduleTopology ℝ Ω
private local instance : IsModuleTopology ℝ Ω := ⟨rfl⟩
private local instance : IsTopologicalRing Ω := IsModuleTopology.isTopologicalRing ℝ Ω

variable {T U : CommGroupScheme (Spec (CommRingCat.of ℝ))}
  (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (f : T ⟶ U)

local notation "ρ" => torusAction ℝ Ω T
local notation "τ" => torusAction ℝ Ω U
local notation "g" => torusLatticeHom ℝ Ω f

theorem realGeometricEquiv_map (y : TorusPoints Ω ((B).obj T)) :
    realGeometricEquiv U (pointsHom ((B).map f) y) =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of ℝ Ω)
        (realGeometricEquiv T y) :=
  Lie.affineBaseChangeEquiv_target ℝ Ω (CommGroupScheme.groupHom f) (A := Ω) y

theorem realExtend_map (x : TorusPoints ℝ T) :
    realExtend U (pointsHom f x) = pointsHom ((B).map f) (realExtend T x) := by
  apply (realGeometricEquiv U).injective
  rw [realGeometricEquiv_extend, realGeometricEquiv_map, realGeometricEquiv_extend]
  exact DFunLike.congr_fun (affinePointsTarget_naturality T.toGrp (CommGroupScheme.groupHom f)
    (CommAlgCat.ofHom (Algebra.ofId ℝ Ω))) x

/-- Push a fixed geometric cocharacter forward along a real morphism. -/
def realFixedMap (m : realFixed T) : realFixed U :=
  ⟨ofAdd (g m.val.toAdd), by
    change τ σ (g m.val.toAdd) = g m.val.toAdd
    rw [← (g).isIntertwining _ _ σ, show ρ σ m.val.toAdd = m.val.toAdd from m.property]⟩

section Affine

variable [IsAffine T.X.left] [IsAffine U.X.left]

theorem realPointSign_map (m : realFixed T) :
    pointsHom f (realPointSign T hT m) = realPointSign U hU (realFixedMap f m) := by
  apply realExtend_injective U
  rw [realExtend_map, realExtend_sign, realExtend_sign]
  exact (cocharacterPoint_comp ((B).obj T) ((B).map f) m.val.toAdd (-1)).symm

theorem realPointNorm_map (y : TorusPoints Ω ((B).obj T)) :
    pointsHom f (realPointNorm T y) = realPointNorm U (pointsHom ((B).map f) y) := by
  change pointsHom f (GaloisPoint.norm ℝ Ω T (realGeometricEquiv T y)) =
    GaloisPoint.norm ℝ Ω U (realGeometricEquiv U (pointsHom ((B).map f) y))
  rw [realGeometricEquiv_map]
  exact GaloisPoint.norm_naturality ℝ Ω f _

end Affine

theorem realNormCharacter_natural (z : ordinaryCocycles τ q) (z' : ordinaryCocycles ρ q)
    (hz : ∀ w, z'.val w = analyticPull g (z.val w)) (y : TorusPoints Ω ((B).obj T)) :
    realNormCharacter T hT z' y = realNormCharacter U hU z (pointsHom ((B).map f) y) :=
  trivialCorrespondence_natural ρ ((B).obj T) (real_split T hT) (AddEquiv.refl _)
    τ ((B).obj U) (real_split U hU) (AddEquiv.refl _) ((B).map f) g (fun _ => rfl)
    (realSplitRestriction U z) (realSplitRestriction T z')
    (fun u => hz (ofComplex (realComplexUnits u))) y

theorem realCorrespondence_natural :
    IsNaturalTorusLLC g q (realCorrespondence U hU) (realCorrespondence T hT) (pointsHom f) := by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := hU.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  let := isAffine_of_isAffineHom U.toGrp.X.hom
  intro z z' hz
  suffices h : realCorrespondence T hT z' =
      (realCorrespondence U hU z).comp (pointsHom f) from DFunLike.congr_fun h
  apply real_character_ext T hT
  · intro m
    change _ = realCorrespondence U hU z (pointsHom f (realPointSign T hT m))
    rw [realPointSign_map hT hU, realCorrespondence_sign, realCorrespondence_sign, hz j]
    rfl
  · intro y
    change _ = realCorrespondence U hU z (pointsHom f (realPointNorm T y))
    rw [realPointNorm_map, realCorrespondence_norm, realCorrespondence_norm]
    exact realNormCharacter_natural hT hU f z z' hz y

theorem real_isNaturalCorrespondence : IsNaturalCorrespondence q realCorrespondence :=
  ⟨realCorrespondence_ordinary, fun _ _ hT hU f => realCorrespondence_natural hT hU f⟩

end Langlands.Endoscopy.TorusLLC
