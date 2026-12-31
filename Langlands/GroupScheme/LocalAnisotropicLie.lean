import Langlands.GroupScheme.LocalAnisotropicLieStatement
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleWeilRestrictionProof
import Langlands.GroupScheme.SimplyConnected.LocalAnisotropicClassificationProof
import Langlands.GroupScheme.Rational.AffineWeilSplitRankProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.AffineWeilBilinearSpecialFibre
import Langlands.GroupScheme.KillingPositiveIndexTransport
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.LieNormOne
import Langlands.Geometry.Building.TameDescent.WeilRestrictionRoots
import Langlands.LocalField.FiniteExtension

/-! # Lie coordinates via Weil evaluation and local anisotropic classification -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands.GroupScheme
open scoped Lie.FieldLie
open CentralSimpleUnits

section Weil

variable (K E : Type u) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  (H : GroupScheme (Spec (CommRingCat.of E))) [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom]

local notation "W" => Geometry.Building.weilRestriction K E H
local notation "ev" => Geometry.Building.weilEvaluation K E H

/-- Evaluation on tangents of a Weil restriction, including semilinearity
and compatibility with the Lie bracket. -/
private theorem weilLieCoordinates :
    ∃ f : Additive (lieKernel W K) →ₛₗ[algebraMap K E] Additive (lieKernel H E),
      Function.Bijective f ∧
      (∀ x, (f x).toMul = Lie.targetMap ev E (Lie.kernelFieldExtension W x.toMul)) ∧
      ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  let a := lieKernelMapLinear W (Algebra.ofId K E)
  let b := (Lie.kernelBaseChangeLieEquiv K E W).symm
  let c := Lie.targetMapLieHom ev E
  let f : Additive (lieKernel W K) →ₛₗ[algebraMap K E] Additive (lieKernel H E) :=
    { toFun := fun x => c (b (a x))
      map_add' := by intros; rw [map_add, map_add, map_add]
      map_smul' := by intros; rw [map_smulₛₗ, map_smul, map_smul]; rfl }
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · exact Geometry.Building.weilLieEvaluation_bijective K E H
  · intro x y
    change c (b (a ⁅x, y⁆)) = ⁅c (b (a x)), c (b (a y))⁆
    have ha : a ⁅x, y⁆ = ⁅a x, a y⁆ :=
      Lie.lieKernelMapLinear_lie (G := W) (Algebra.ofId K E) x y
    rw [ha, LieEquiv.map_lie, LieHom.map_lie]

end Weil

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
/-- Pass to the absolutely almost-simple group in the Weil restriction,
classify it, and identify its tangent Lie algebra over the ground field. -/
theorem localAnisotropicLie : LocalAnisotropicLieStatement.{u} := by
  intro K _ _ _ _ G _ hsc ha han
  obtain ⟨E, fieldE, algE, finE, sepE, H, _, _, hscH, haH, ⟨i⟩⟩ :=
    simplyConnectedAlmostSimpleWeilRestriction K G hsc ha
  have hred := hscH.isSemisimple.isConnectedReductive
  have hanH : IsAnisotropic H := by
    unfold IsAnisotropic
    rw [← affineWeilSplitRank K E H hred, ← splitRank_eq_of_iso i]
    exact han
  let := LocalField.FiniteExtension.normedField K E
  let := LocalField.FiniteExtension.valuativeRel K E
  let := LocalField.FiniteExtension.isLocalField K E
  have : IsAffineHom H.X.hom := isAffineHom_of_isAffine _
  obtain ⟨D, divD, algD, finD, centD, ⟨j⟩⟩ :=
    localAnisotropicSimplyConnectedClassification E H hscH haH hanH
  let algKD : Algebra K D := Algebra.compHom D (algebraMap K E)
  let tower : IsScalarTower K E D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let m := i ≪≫ AffineWeil.mapIso K E j
  let t := lieKernelLieEquivOfIso m K
  obtain ⟨f, hf, hpt, hbr⟩ := weilLieCoordinates K E (normOne E D)
  obtain ⟨e, he, hcomm⟩ := normOneLie E D
  let g : Additive (lieKernel G K) →ₗ[K] LinearMap.ker (CentralSimple.reducedTraceLinear E D) :=
    { toFun := fun x => e (f (t x))
      map_add' := by intros; rw [map_add t, map_add f, map_add e]
      map_smul' := by
        intros
        rw [map_smul t, map_smulₛₗ f, map_smul e, IsScalarTower.algebraMap_smul]
        rfl }
  have hg : Function.Bijective g := e.bijective.comp (hf.comp t.bijective)
  refine ⟨E, fieldE, algE, finE, sepE, D, divD, algD, finD, centD,
    algKD, tower, m, LinearEquiv.ofBijective g hg, ?_, ?_⟩
  · intro x
    have hx := he (f (t x))
    rw [hpt] at hx
    exact hx
  · intro x y
    change (e (f (t ⁅x, y⁆))).val = _
    rw [LieEquiv.map_lie, hbr]
    exact hcomm _ _

end Langlands.GroupScheme
