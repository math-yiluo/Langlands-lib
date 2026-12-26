import Langlands.Ngo.OrdinaryNormalization
import Langlands.Ngo.OrdinaryResultantProof
import Langlands.Ngo.Nonstandard.OrbitalScaling
import Langlands.Ngo.CameralTwistedFixedProof
import Langlands.Ngo.CameralTwistedTransferProof

/-! # Common scaling and the ordinary comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped NNReal
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo

open Nonstandard Nonstandard.ReductiveLieOrbit
open Endoscopy.ActionOrbital Endoscopy.StableOrbit Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality

universe u i y

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

section
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] (d : ReductiveLieOrbit J)

local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
local notation "x" => fixedSection d.L d.point
local notation "X" => (cover k d.L ⟶ d.lie.X)

private local instance : IsAffine d.G.X.left := by
  have := d.reductive.isAffineHom
  exact isAffine_of_isAffineHom d.G.X.hom
private local instance : LocallyOfFiniteType d.G.X.hom := by
  have := d.reductive.smooth
  infer_instance
private local instance : MulAction Γ X := galoisOnSections d.L d.lie.X
private local instance : MulAction B X := actionOnSections d.L d.lie.adjointAction
private local instance : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction
private local instance : Finite (RationalClasses B x) := d.finite
private local instance : TopologicalSpace B := d.G.affinePointsTopologicalSpace _
private local instance : IsTopologicalGroup B := d.G.affinePointsIsTopologicalGroup _
private local instance : MeasurableSpace (fixedGroup Γ B) := borel _
private local instance : BorelSpace (fixedGroup Γ B) := ⟨rfl⟩
private local instance : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
private local instance : MeasurableSpace (rationalPoints J.toGrp) := borel _
private local instance : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
private local instance : IsTopologicalGroup (rationalPoints J.toGrp) := rationalPoint_isTopologicalGroup k J.toGrp

/-- With the ambient group measure fixed, the κ-weighted integral scales
inversely with the centralizer measure. -/
theorem kappaLieIntegral_smul (dt du : pointMeasure J) [dt.IsHaarMeasure] [du.IsHaarMeasure]
    {b : ℝ≥0} (h : du = b • dt) (χ : TorusH1 k d.L J →* ℂˣ) :
    b • kappaLieIntegral d du χ = kappaLieIntegral d dt χ := by
  unfold kappaLieIntegral kappaOrbitalIntegral
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_smul_comm]
  unfold classIntegral orbitalIntegral
  rw [← integral_smul_nnreal_measure, d.class_measure_smul dt du h c]
  rfl

end

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {J K : CommGroupScheme (Spec (.of F))} [IsAffine J.X.left] [IsAffine K.X.left]
local notation "R" => rationalPoints J.toGrp
local notation "S" => rationalPoints K.toGrp
private local instance : TopologicalSpace R := rationalPointTopology F J.X
private local instance : TopologicalSpace S := rationalPointTopology F K.X
private local instance : MeasurableSpace R := borel _
private local instance : MeasurableSpace S := borel _
private local instance : BorelSpace R := ⟨rfl⟩
private local instance : BorelSpace S := ⟨rfl⟩
private local instance [LocallyOfFiniteType J.X.hom] : IsTopologicalGroup R :=
  rationalPoint_isTopologicalGroup F J.toGrp

private def pointIso (e : J.toGrp ≅ K.toGrp) : R ≃ₜ* S where
  toFun := rationalPoints.map e.hom
  invFun := rationalPoints.map e.inv
  left_inv x := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      e.hom_inv_id]
    exact Category.comp_id x
  right_inv x := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      e.inv_hom_id]
    exact Category.comp_id x
  map_mul' := map_mul _
  continuous_toFun := continuous_rationalPointMap F e.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F e.inv.hom.hom

private theorem mapHaar [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType K.X.hom]
    (e : J.toGrp ≅ K.toGrp) (dt : pointMeasure J) [dt.IsHaarMeasure] :
    (dt.map (rationalPoints.map e.hom)).IsHaarMeasure :=
  (pointIso (J := J) (K := K) e).isHaarMeasure_map dt

private theorem scaleHaar [LocallyOfFiniteType J.X.hom] (e : J.toGrp ≅ K.toGrp)
    (dt dt' : pointMeasure J) [dt.IsHaarMeasure] [dt'.IsHaarMeasure] :
    ∃ b : ℝ≥0, b ≠ 0 ∧ dt' = b • dt ∧
      dt'.map (rationalPoints.map e.hom) = b • dt.map (rationalPoints.map e.hom) := by
  let := rationalPoint_locallyCompactSpace F J.toGrp
  let := rationalPoint_secondCountableTopology F J.toGrp
  let b := Measure.haarScalarFactor dt' dt
  have hb : dt' = b • dt := Measure.isMulLeftInvariant_eq_smul dt' dt
  refine ⟨b, (Measure.haarScalarFactor_pos_of_isHaarMeasure dt' dt).ne', hb, ?_⟩
  rw [hb]
  exact Measure.map_smul b (f := ⇑(pointIso (J := J) (K := K) e))
    (pointIso (J := J) (K := K) e).continuous.measurable.aemeasurable

end

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  cameral_isAffine cameral_locallyOfFiniteType

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})

private theorem uniqueMatch :
    ∃! e : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K e.hom := by
  exact TorsorDatum.IsTransfer.existsUnique_torusIso (d := P.d) (E := P.E) (A := P.A) (B := P.B)
    P.transfer cameralTwistedFixed cameralTwistedTransfer P.good P.reg P.J P.K

private local instance : TopologicalSpace (rationalPoints P.J.group.toGrp) :=
  rationalPointTopology P.F P.J.group.X
private local instance : TopologicalSpace (rationalPoints P.K.group.toGrp) :=
  rationalPointTopology P.F P.K.group.X
private local instance : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
private local instance : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _

variable {P}

private theorem Matching.map_eq {dt : pointMeasure P.J.group} {du : pointMeasure P.K.group}
    (hm : P.Matching dt du) (e : P.J.group.toGrp ≅ P.K.group.toGrp)
    (he : Cameral.MatchesTori P.framed P.J P.K e.hom) : dt.map (rationalPoints.map e.hom) = du := by
  obtain ⟨f, hf, h⟩ := hm
  rw [(uniqueMatch P).unique he hf]
  exact h

/-- The endoscopic measure can always be taken to be the pushforward,
and is forced by the ambient measure. -/
theorem existsUnique_matching (P : OrdinaryPair.{u,i,y}) (dt : pointMeasure P.J.group)
    [dt.IsHaarMeasure] : ∃! du : pointMeasure P.K.group, du.IsHaarMeasure ∧ P.Matching dt du := by
  obtain ⟨e, he⟩ := (uniqueMatch P).exists
  exact ⟨dt.map (rationalPoints.map e.hom),
    ⟨mapHaar (J := P.J.group) (K := P.K.group) e dt, e, he, rfl⟩,
    fun _ h => (h.2.map_eq e he).symm⟩

private theorem Matching.scale {dt dt' : pointMeasure P.J.group}
    [dt.IsHaarMeasure] [dt'.IsHaarMeasure] {du du' : pointMeasure P.K.group}
    (hm : P.Matching dt du) (hm' : P.Matching dt' du') :
    ∃ b : ℝ≥0, b ≠ 0 ∧ dt' = b • dt ∧ du' = b • du := by
  obtain ⟨e, he⟩ := (uniqueMatch P).exists
  rw [← hm.map_eq e he, ← hm'.map_eq e he]
  exact scaleHaar (J := P.J.group) (K := P.K.group) e dt dt'

end OrdinaryPair

private theorem cancelScale {b : ℝ≥0} (hb : b ≠ 0) {x y : ℂ} (h : b • x = b • y) : x = y := by
  simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul] using congrArg (b⁻¹ • ·) h

/-- Reduction to the intrinsic exponent at any one matching pair of Haar measures. -/
theorem ordinaryNormalization : OrdinaryNormalizationStatement.{u,i,y} := by
  intro P
  let : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
  let : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
  let : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
  let : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
  intro dt _
  refine ⟨P.existsUnique_matching dt, ?_⟩
  intro du _ hm
  obtain ⟨⟨a⟩, ⟨T, h⟩, hr⟩ := ordinaryResultant P
  constructor
  · intro hc χ hχ
    rw [← (hr a h).2.2.2.2.2]
    exact hc dt du hm χ hχ a h
  · intro hc dt' du' _ _ hm' χ hχ a' T' h'
    obtain ⟨b, hb, ht, hu⟩ := hm.scale hm'
    apply cancelScale hb
    rw [(hr a' h').2.2.2.2.2, kappaLieIntegral_smul P.s dt dt' ht χ, ← mul_smul_comm,
      P.t.orbital_smul du du' hu]
    exact hc χ hχ

end Langlands.Ngo
