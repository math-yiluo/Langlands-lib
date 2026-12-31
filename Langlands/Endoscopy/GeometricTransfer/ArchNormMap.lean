import Langlands.Endoscopy.GeometricTransfer.ArchNormTopology
import Langlands.Endoscopy.GeometricTransfer.NormTraceGraph

/-! # Continuous norm on complex semisimple parameters -/

noncomputable section
open Set Topology CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.GeometricNorm
open Langlands.GroupScheme SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
open TorusCharacteristic
open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass

universe u
variable {F : Type u} [RCLike F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {n : ℕ}
local notation "K" => AlgebraicClosure F
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

variable (D : TwistedTrace.Coordinates α) (e : TwistedTrace.Embedding F)

theorem continuous_atGeometric [IsAffine (geometricGroup G).X.left] :
    letI := e.field
    letI := rationalPointTopology K (geometricGroup G).X
    Continuous (D.atGeometric e) := by
  let := e.field
  let := rationalPointTopology K (geometricGroup G).X
  refine continuous_pi fun i => e.homeo.continuous.comp ?_
  let P := D.traces.test i
  exact (P.rep.rationalMatrixContinuousMap.continuous.mul (continuous_const (y := P.op))).matrix_trace

private theorem pair_conj (a b : GL (Fin n) ℂ) : pair (a⁻¹ * b * a) = pair b := by
  have hc (u : GL (Fin n) ℂ) : coeff (a⁻¹ * u * a).val = coeff u.val := by
    funext i
    rw [coeff, coeff, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
  exact Prod.ext (hc b) (by
    change coeff ((a⁻¹ * b * a)⁻¹).val = coeff (b⁻¹).val
    rw [show (a⁻¹ * b * a)⁻¹ = a⁻¹ * b⁻¹ * a by group, hc])

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormData α θ)
  (A : TwistedTrace.Coordinates θ) (σ : MatrixRepresentation (geometricGroup H) (Fin n))

abbrev Space (A : TwistedTrace.Coordinates θ) (n : ℕ) :=
  (Fin A.size → ℂ) × ((Fin n → ℂ) × (Fin n → ℂ))

/-- Target traces with characteristic data relative to the geometric central origin. -/
def targetPoint (y : rationalPoints (geometricGroup H)) : Space A n :=
  (A.atGeometric e y, pair (Matrix.GeneralLinearGroup.map e.map
    (σ.rationalMatrix (y * N.chart.e'⁻¹))))

theorem translate_conj (g y : rationalPoints (geometricGroup H)) :
    (rationalTwist (geometricTwist θ)).conj g y * N.chart.e'⁻¹ = g⁻¹ * (y * N.chart.e'⁻¹) * g := by
  have h := conj_at_origin (geometricTwist θ) N.chart.e' g (y * N.chart.e'⁻¹)
  rw [inv_mul_cancel_right, N.chart.central, Iso.refl_hom, rationalPoints.map_apply,
    Grp.id_hom_hom, Category.comp_id] at h
  rw [h, mul_inv_cancel_right]

theorem targetPoint_conj (g y : rationalPoints (geometricGroup H)) :
    targetPoint e N A σ ((rationalTwist (geometricTwist θ)).conj g y) = targetPoint e N A σ y := by
  unfold targetPoint
  rw [A.atGeometric_conj, translate_conj, map_mul σ.rationalMatrix, map_mul σ.rationalMatrix,
    map_inv σ.rationalMatrix, map_mul, map_mul, map_inv, pair_conj]

abbrev onTorus (t : rationalPoints N.chart.Q.torus.toGrp) : Space A n :=
  targetPoint e N A σ (N.chart.targetT t * N.chart.e')

theorem proper_onTorus (hσ : IsClosedSubgroup σ) [IsAffine N.chart.Q.torus.X.left] :
    letI := e.field
    letI := rationalPointTopology K N.chart.Q.torus.X
    IsProperMap (onTorus e N A σ) := by
  let := e.field
  let := rationalPointTopology K N.chart.Q.torus.X
  have := N.chart.Q.isConnectedReductive.smooth
  have : IsAffine (geometricGroup H).X.left := isAffine_of_isAffineHom (geometricGroup H).X.hom
  let := rationalPointTopology K (geometricGroup H).X
  let : IsTopologicalGroup (rationalPoints (geometricGroup H)) :=
    rationalPoint_isTopologicalGroup K (geometricGroup H)
  have hc : Continuous N.chart.targetT := continuous_rationalPointMap K N.chart.Q.inclusion.hom.hom
  have hp := e.proper_torus N.chart.Q.isSplitTorus N.chart.Q.inclusion
    N.chart.Q.isMaximalTorus.2.1 σ hσ
  have he : onTorus e N A σ = fun t => (A.atGeometric e (N.chart.targetT t * N.chart.e'),
      pair (Matrix.GeneralLinearGroup.map e.map (σ.rationalMatrix (N.chart.targetT t)))) := by
    funext t
    rw [onTorus, targetPoint, mul_inv_cancel_right]
  rw [he]
  exact isProperMap_of_comp_of_t2
    (((continuous_atGeometric A e).comp (hc.mul continuous_const)).prodMk hp.continuous)
      continuous_snd hp

variable (hθ : FiniteGeometricOuterOrder θ) (hσ : IsClosedSubgroup σ)

include hθ hσ in
theorem exists_norm : ∃ w : C(Space A n, Fin D.size → ℂ), ∀ t,
    w (onTorus e N A σ (N.chart.ξPoints t)) = D.atGeometric e (N.chart.sourceT t * N.chart.e) := by
  let := e.field
  have := e.properSpace
  have := N.chart.P.isConnectedReductive.smooth
  have : IsAffine (geometricGroup G).X.left := isAffine_of_isAffineHom (geometricGroup G).X.hom
  have : IsAffine N.chart.P.torus.X.left := isAffine_of_isAffineHom N.chart.P.torus.X.hom
  have : IsAffineHom N.chart.Q.torus.X.hom := N.chart.Q.isSplitTorus.isAffineHom
  have : IsAffine N.chart.Q.torus.X.left := isAffine_of_isAffineHom N.chart.Q.torus.X.hom
  have := N.chart.Q.isSplitTorus.smooth
  let := rationalPointTopology K (geometricGroup G).X
  let := rationalPointTopology K N.chart.P.torus.X
  let := rationalPointTopology K N.chart.Q.torus.X
  let : IsTopologicalGroup (rationalPoints (geometricGroup G)) :=
    rationalPoint_isTopologicalGroup K (geometricGroup G)
  have hc : Continuous N.chart.sourceT := continuous_rationalPointMap K N.chart.P.inclusion.hom.hom
  have hq := quotient (CommGroupScheme.groupHom N.chart.ξ) N.chart.onto
  refine extend hq (proper_onTorus e N A σ hσ)
    ((continuous_atGeometric D e).comp (hc.mul continuous_const)) ?_
  intro a b hab
  have ht := (A.atGeometric_eq e).mp (congrArg Prod.fst hab)
  apply (D.atGeometric_eq e).mpr
  exact functional N D A hθ ⟨a, ht, rfl⟩ ⟨b, rfl, rfl⟩

/-- An extension of the geometric norm, with arbitrary values off the parameter image. -/
def normMap (hθ : FiniteGeometricOuterOrder θ) (hσ : IsClosedSubgroup σ) :
    C(Space A n, Fin D.size → ℂ) :=
  (exists_norm D e N A σ hθ hσ).choose

include hθ hσ in
theorem norm_related {x : rationalPoints (geometricGroup G)}
    {y : rationalPoints (geometricGroup H)} (h : N.chart.Related y x) :
    normMap D e N A σ hθ hσ (targetPoint e N A σ y) = D.atGeometric e x := by
  obtain ⟨t, a, b, rfl, rfl⟩ := h
  rw [D.atGeometric_conj, targetPoint_conj]
  exact (exists_norm D e N A σ hθ hσ).choose_spec t

/-- Restriction of the geometric target parameter to rational points. -/
def targetValue (δ : rationalPoints H) : Space A n := targetPoint e N A σ (up H δ)

theorem targetValue_fst (δ : rationalPoints H) :
    (targetValue e N A σ δ).1 = A.complexValue e δ := A.atGeometric_rational e δ

theorem finite_targetValue (ha : FiniteGeometricOuterOrder α)
    (p : rationalPoints (geometricGroup G)) : (targetValue e N A σ '' target N p).Finite :=
  finite_image N p ha _ (targetPoint_conj e N A σ)

include hθ hσ in
theorem norm_target (ha : FiniteGeometricOuterOrder α)
    {p : rationalPoints (geometricGroup G)} (hp : TwistedTrace.ClosedOrbit (geometricTwist α) p)
    {δ : rationalPoints H} (hδ : TwistedSemisimple θ δ) :
    δ ∈ target N p ↔ normMap D e N A σ hθ hσ (targetValue e N A σ δ) = D.atGeometric e p := by
  refine ⟨fun h => norm_related D e N A σ hθ hσ h.2, fun h => ?_⟩
  obtain ⟨t, ht⟩ := N.target_parameter hδ
  rw [targetValue, norm_related D e N A σ hθ hσ ht, D.atGeometric_eq] at h
  have hG := N.chart.P.isConnectedReductive
  have := hG.smooth
  have : IsAffine (geometricGroup G).X.left := isAffine_of_isAffineHom (geometricGroup G).X.hom
  obtain ⟨g, hg⟩ := (D.traces.eq_iff_conj hG (closed_torus N.chart ha t) hp).mp h
  obtain ⟨s, a, b, hs, hb⟩ := ht
  exact ⟨hδ, s, a * g, b, by rw [TwistedSpace.conj_mul, hs, hg], hb⟩

end Langlands.Endoscopy.GeometricTransfer.GeometricNorm
