import Langlands.BaseChange.ArchimedeanRadicalDisplacement
import Langlands.BaseChange.WeylHaarScaling

/-! # The radical change of variables over a nonarchimedean local field -/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open MeasureTheory
open Langlands.GeneralLinear
open scoped Matrix.Norms.Elementwise

namespace Langlands.BaseChange

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]

local notation "V" => B.RadicalCoordinates F
local notation "U" => B.unipotentRadical F
local notation "coord" => B.radicalCoordinates F
local notation "point" => Equiv.symm (B.radicalCoordinates F)
local notation "V[" ij "]" => Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) F

/-- The nonarchimedean radical displacement scales the measure in the upper block
coordinates by the inverse residue-normalized determinant of its linear part. -/
def NonarchimedeanRadicalDisplacementStatement (m : B.Levi F) (μ : ∀ ij : B.UpperPair, Measure (V[ij])) : Prop :=
  have := ‹BorelSpace (B.unipotentRadical F)›;
  have := ‹BorelSpace F›;
  (∀ ij, (μ ij).IsAddHaarMeasure) → (parabolicRadicalDisplacementLinearPart B m).det ≠ 0 →
  ((Measure.pi μ).map point).map (parabolicRadicalDisplacement B m) =
    (residueAbsoluteNNReal F (parabolicRadicalDisplacementLinearPart B m).det)⁻¹ •
      (Measure.pi μ).map point

set_option maxHeartbeats 4800000 in
theorem nonarchimedeanRadicalDisplacement (m : B.Levi F) (μ : ∀ ij : B.UpperPair, Measure (V[ij])) :
    NonarchimedeanRadicalDisplacementStatement B m μ := by
  intro hμ hD
  classical
  let := LocalGalois.localNormedField F
  let : ∀ ij, (μ ij).IsAddHaarMeasure := hμ
  let : SecondCountableTopology F := Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : ∀ ij : B.UpperPair, SecondCountableTopology (V[ij]) := fun ij =>
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let : ∀ ij : B.UpperPair, LocallyCompactSpace (V[ij]) := fun ij =>
    inferInstanceAs (LocallyCompactSpace (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let : ∀ ij : B.UpperPair, MeasurableAdd₂ (V[ij]) := fun ij => by infer_instance
  let : ∀ ij : B.UpperPair, MeasurableAdd (V[ij]) := fun ij => by infer_instance
  let : ∀ ij : B.UpperPair, SigmaFinite (μ ij) := fun ij => by infer_instance
  let : BorelSpace V := Pi.borelSpace
  let : IsModuleTopology F V := isModuleTopologyOfFiniteDimensional
  let D := parabolicRadicalDisplacementLinearPart B m
  let e := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (show D.det ≠ 0 from hD))
  have he (X : V) : e X = D X := LinearMap.equivOfIsUnitDet_apply _ _
  have hDinj : Function.Injective D := fun X Y h => e.injective ((he X).trans (h.trans (he Y).symm))
  have hcoord (X Y : V) (ij : B.UpperPair) (h : D X ij = D Y ij) : X ij = Y ij := by
    have hs : D (Pi.single ij (X ij)) = D (Pi.single ij (Y ij)) := by
      funext kl
      by_cases hkl : kl = ij
      · subst kl
        simpa only [D, parabolicRadicalDisplacementLinearPart_apply, Pi.single_eq_same] using h
      · simp [D, parabolicRadicalDisplacementLinearPart_apply, Pi.single_eq_of_ne hkl]
    simpa using congrFun (hDinj hs) ij
  let eL : V ≃L[F] V :=
    { toLinearEquiv := e
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  let c := B.radicalCoordinatesHomeomorph F
  let f : V → V := fun X => coord (parabolicRadicalDisplacement B m (point (e.symm X))) - X
  have hf : Continuous f :=
    (c.continuous.comp ((continuous_parabolicRadicalDisplacement B m).comp
      (c.symm.continuous.comp eL.symm.continuous))).sub continuous_id
  let distance (ij : B.UpperPair) := ij.1.2.val - ij.1.1.val
  have hdep (ij : B.UpperPair) (X Y : V)
      (h : ∀ kl : B.UpperPair, distance kl < distance ij → X kl = Y kl) : f X ij = f Y ij := by
    have hX (Z : V) : D (e.symm Z) = Z := by rw [← he, e.apply_symm_apply]
    have h' (kl : B.UpperPair) (hkl : distance kl < distance ij) : e.symm X kl = e.symm Y kl :=
      hcoord _ _ kl (by rw [hX, hX, h kl hkl])
    simpa only [f, Pi.sub_apply, Equiv.apply_symm_apply, hX, D] using
      parabolicRadicalDisplacementCorrection_agree B m (point (e.symm X))
        (point (e.symm Y)) ij (by simpa only [Equiv.apply_symm_apply] using h')
  let T : V → V := fun X ij => f X ij + X ij
  have hT : MeasurePreserving T (Measure.pi μ) (Measure.pi μ) :=
    Langlands.HarmonicAnalysis.finiteTriangularTranslation B.UpperPair (fun ij => V[ij])
      μ distance f hf.measurable hdep
  have hcomp : parabolicRadicalDisplacement B m ∘ point = point ∘ T ∘ e := by
    funext X
    apply (coord).injective
    change coord (parabolicRadicalDisplacement B m (point X)) = coord (point (T (e X)))
    rw [Equiv.apply_symm_apply]
    funext ij
    change _ = (coord (parabolicRadicalDisplacement B m (point (e.symm (e X)))) ij - e X ij) + e X ij
    rw [e.symm_apply_apply, sub_add_cancel]
  have hs : (Measure.pi μ).map e = (residueAbsoluteNNReal F D.det)⁻¹ • Measure.pi μ := by
    have h := map_linearEquiv_residueAbsolute F (Measure.pi μ) eL
    change (Measure.pi μ).map e = (residueAbsoluteNNReal F e.toLinearMap.det)⁻¹ • Measure.pi μ at h
    rwa [show e.toLinearMap = D from LinearMap.ext he] at h
  have hpoint : Measurable (point : V → U) := c.symm.measurable
  have hme : Measurable (e : V → V) := eL.continuous.measurable
  rw [Measure.map_map (continuous_parabolicRadicalDisplacement B m).measurable hpoint,
    hcomp, ← Measure.map_map hpoint (hT.measurable.comp hme),
    ← Measure.map_map hT.measurable hme, hs,
    Measure.map_smul _ hT.measurable.aemeasurable, hT.map_eq,
    Measure.map_smul _ hpoint.aemeasurable]

end Langlands.BaseChange
