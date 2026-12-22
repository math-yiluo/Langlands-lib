import Langlands.Endoscopy.Weighted.FacetWeightSplit
import Langlands.Endoscopy.Weighted.CentralizerDescent
import Langlands.Endoscopy.Weighted.WeightTransportProof

/-! # Euclidean chambers of the face of an inherited parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie
open Classical

universe i x y r u w w'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Inherited.Parabolic

local instance faceChambersRelativeMeas : MeasurableSpace (t.relative e S T) := borel _
local instance faceChambersRelativeBorel : BorelSpace (t.relative e S T) := ⟨rfl⟩

/-- Euclidean coordinates for the chambers of `M` inside the parabolic `J.Q`: a root set `R₀`
on `a` (`𝔞_M`) and a face `F₀` of `(R₀, a)` such that the chambers of `M` lying in `J.Q`
correspond to the chambers of `(R₀, a)` containing `F₀`, together with coordinates of the
heights of `M` in `a` and a linear isometry from the relative space `a ∩ 𝔞_{F₀}^⊥` of the face
onto the relative flat `t.relative e S T` of the chart, carrying the projected coordinates to the
projected heights of the chart. -/
structure FaceChambers (J : Y.Parabolic T q) (R₀ : Finset E) (a : Submodule ℝ E)
    (F₀ : Finset E) where
  /-- The chambers of `M` in `J.Q` as the chambers of `(R₀, a)` containing `F₀`. -/
  chamber : J.Chambers ≃ {S : GMFamily.parabolics R₀ a // F₀ ⊆ S.val}
  /-- Coordinates in `a` of the heights of `M`. -/
  coord : (rationalCharacters Y.M.G →+ ℝ) →ₗ[ℝ] a
  /-- The relative space of the face, identified with the relative flat of the chart. -/
  isometry : ↥(a ⊓ (faceSpace R₀ a F₀)ᗮ) ≃ₗᵢ[ℝ] t.relative e S T
  /-- The isometry carries the projected coordinates to the projected heights. -/
  project : ∀ H : rationalCharacters Y.M.G →+ ℝ,
    isometry ((a ⊓ (faceSpace R₀ a F₀)ᗮ).orthogonalProjectionOnto (coord H : E)) =
      Y.M.project t e Y.height T H

variable {J : Y.Parabolic T q} {R₀ : Finset E} {a : Submodule ℝ E} {F₀ : Finset E}

/-- **The face weight of `J` in Euclidean coordinates.** If the heights `H` in `a` of the
chambers of `(R₀, a)` containing `F₀` are the coordinates of the heights `H_P(g)` of the
corresponding chambers of `M` in `J.Q`, the face weight of `J` at `g` is the projected weight
of the face `F₀` at the vertices `-H`. -/
theorem FaceChambers.faceWeight_eq (X : J.FaceChambers R₀ a F₀) (g : rationalPoints Y.C.G)
    (H : Finset E → a)
    (hH : ∀ c : J.Chambers,
      H (X.chamber c).val.val = X.coord ((Y.parabolics.chart c.val).height g)) :
    J.faceWeight g = projectedWeight (a ⊓ (faceSpace R₀ a F₀)ᗮ)
      (fun S : {S : GMFamily.parabolics R₀ a // F₀ ⊆ S.val} => ((-H) S.val.val : E)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set U := a ⊓ (faceSpace R₀ a F₀)ᗮ with hU
  set z : {S : GMFamily.parabolics R₀ a // F₀ ⊆ S.val} → U :=
    fun S => U.orthogonalProjectionOnto ((-H) S.val.val : E) with hz
  have hrange : arthurWeight volume z = arthurWeight volume (z ∘ X.chamber) := by
    unfold arthurWeight
    rw [Set.range_comp, X.chamber.surjective.range_eq, Set.image_univ]
  have hv : ∀ c : J.Chambers, Y.parabolics.vertex (Y.M.project t e Y.height T) g c.val =
      X.isometry (z (X.chamber c)) := by
    intro c
    rw [hz]
    simp only [LocalParabolics.vertex, Pi.neg_apply, hH c, ← map_neg]
    exact (X.project _).symm
  have ht := weightTransport (volume : Measure U) (volume : Measure (t.relative e S T))
    X.isometry.toLinearEquiv 1 one_pos
    (by rw [one_smul]; exact X.isometry.measurePreserving.map_eq.symm) 1 one_pos
    (-Y.parabolics.vertex (Y.M.project t e Y.height T) g 0) (z ∘ X.chamber)
  simp only [NNReal.coe_one, one_pow, one_mul, one_smul, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearEquiv] at ht
  unfold faceWeight projectedWeight
  rw [← hz, hrange, ← ht]
  exact congrArg (arthurWeight volume) (funext fun c => by rw [hv c, neg_add_eq_sub])

/-- **The face weight of `J` as a twisted weight** (Waldspurger 2009, §6.9, the weights
`v^{S'}_{M'}` of the faces `S'` in (14)). Under `WeightHullStatement`, for a root set `R₀` with
Levi space `a`, a face `F₀` and heights `H` whose negatives form a positive orthogonal set, the
face weight of `J` at `g` is the twisted weight of the Levi roots of `F₀` at the heights
`S ↦ H (F₀ ∪ S)`. -/
theorem FaceChambers.faceWeight_eq_twistedWeight (hW : WeightHullStatement.{w'})
    (X : J.FaceChambers R₀ a F₀) (hR : IsRootSet R₀) (ha : IsLeviSpace R₀ a)
    (hF : F₀ ∈ faces R₀ a) (g : rationalPoints Y.C.G) (H : Finset E → a)
    (hH : ∀ c : J.Chambers,
      H (X.chamber c).val.val = X.coord ((Y.parabolics.chart c.val).height g))
    (hpos : IsPositiveOrthogonalSet R₀ a (-H)) :
    (J.faceWeight g : ℂ) = twistedWeight (leviRoots R₀ F₀) a (fun S => H (F₀ ∪ S)) := by
  rw [X.faceWeight_eq g H hH]
  exact _root_.Langlands.Endoscopy.Weighted.faceWeight_eq_twistedWeight hW hR ha hF hpos

/-- The weight of `J` at the class of `l ∈ L(F)` as a twisted weight: the previous theorem at
`l g`. -/
theorem FaceChambers.weight_mk_eq_twistedWeight (hW : WeightHullStatement.{w'})
    (X : J.FaceChambers R₀ a F₀) (hR : IsRootSet R₀) (ha : IsLeviSpace R₀ a)
    (hF : F₀ ∈ faces R₀ a) (z : RationalLie.Space Y.M.G)
    (hz : J.centralizer z ≤ (rationalPoints.map J.j).range) (g : rationalPoints Y.C.G)
    (l : rationalPoints J.L.G) (H : Finset E → a)
    (hH : ∀ c : J.Chambers, H (X.chamber c).val.val =
      X.coord ((Y.parabolics.chart c.val).height (rationalPoints.map J.l l * g)))
    (hpos : IsPositiveOrthogonalSet R₀ a (-H)) :
    (J.weight z hz g (Quotient.mk _ l) : ℂ) =
      twistedWeight (leviRoots R₀ F₀) a (fun S => H (F₀ ∪ S)) := by
  rw [J.weight_mk z hz g l]
  exact X.faceWeight_eq_twistedWeight hW hR ha hF _ H hH hpos

end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet
