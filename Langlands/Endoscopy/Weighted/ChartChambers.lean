import Langlands.Endoscopy.Weighted.FacetHeight
import Langlands.Endoscopy.Weighted.CentralizerChambers

/-! # Chart integrals in the coordinates of centralizer chambers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open GMFamily
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped ValuativeRel CategoryTheory.MonObj NNReal RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w w' v₁ v₂
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace LocalParabolics

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}

/-- The weight of the vertices does not depend on the Euclidean realization of the heights,
up to a linear isometry: if `φ ∘ π₁ = π₂` for a linear isometry `φ`, the hull volumes of the
vertices for `π₁` and for `π₂` agree. -/
theorem weight_vertex_isometry (D : LocalParabolics B i)
    {V₁ : Type v₁} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [MeasurableSpace V₁] [BorelSpace V₁]
    {V₂ : Type v₂} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [MeasurableSpace V₂] [BorelSpace V₂]
    (π₁ : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V₁) (π₂ : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V₂)
    (φ : V₁ ≃ₗᵢ[ℝ] V₂) (hφ : ∀ H, φ (π₁ H) = π₂ H) (g : rationalPoints G) :
    arthurWeight volume (D.vertex π₂ g) = arthurWeight volume (D.vertex π₁ g) := by
  have ht := weightTransport (volume : Measure V₁) (volume : Measure V₂) φ.toLinearEquiv 1
    one_pos (by rw [one_smul]; exact φ.measurePreserving.map_eq.symm) 1 one_pos 0
    (D.vertex π₁ g)
  have hv : D.vertex π₂ g = fun a => 0 + (1 : ℝ) • φ.toLinearEquiv (D.vertex π₁ g a) := by
    funext a
    simp only [vertex, zero_add, one_smul, LinearIsometryEquiv.coe_toLinearEquiv, hφ]
  rw [hv, ht]
  simp

end LocalParabolics

namespace Facet

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local instance chartChambersPointTop : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance chartChambersQuotientMeas (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
local instance chartChambersRelativeMeas (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (S U : Set D.I) : MeasurableSpace (t.relative e S U) := borel _
local instance chartChambersRelativeBorel (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (S U : Set D.I) : BorelSpace (t.relative e S U) := ⟨rfl⟩

variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

/-- A linear isometry from the relative space `relativeSpace R' b` of centralizer chamber data
`C` onto the relative flat `t.relative e S U` of a chart, carrying the heights `C.vertexMap` of
`C` to the projected heights `M.project t e h U` of the chart. -/
structure Chart.ChamberIsometry (M : Chart S P) (t : Transport R k)
    (e : V ≃ₗ[ℝ] RealCocharacters D) (h : Function.Bijective (M.eval t e)) (U : Set D.I)
    {N : IntegralModel ↥𝒪[F] F G} {j : M.G ⟶ G} {B' : IntegralModel ↥𝒪[F] F G'}
    {ψ : G' ⟶ G} {i' : M' ⟶ G'} {R' R₀ : Finset E} {b a : Submodule ℝ E}
    (C : CentralizerChambers N B' ψ j i' R' R₀ b a) where
  /-- The isometry of the two Euclidean realizations of the heights. -/
  isometry : relativeSpace R' b ≃ₗᵢ[ℝ] t.relative e S U
  /-- The isometry carries the heights of `C` to the projected heights of the chart. -/
  vertexMap_eq : ∀ H, isometry (C.vertexMap H) = M.project t e h U H

omit [Smooth G.X.hom] in
/-- **Chart integrals through centralizer chambers.** Let `C` be centralizer chamber data whose
ambient parabolics are those of the chart integral, and let `φ` be a `ChamberIsometry`: a linear
isometry from the relative space `relativeSpace R' b` of `C` onto the relative flat `t.relative e S U` of the
chart carrying `C.vertexMap` to `M.project t e h U`. Then the chart integral is the weighted
Lie orbital integral with the vertices `C.ambient.vertices C.vertexMap` of `C`. -/
theorem Chart.integral_eq_vertexMap (M : Chart S P) (t : Transport R k)
    (e : V ≃ₗ[ℝ] RealCocharacters D) (h : Function.Bijective (M.eval t e)) (U : Set D.I)
    {N : IntegralModel ↥𝒪[F] F G} {j : M.G ⟶ G} {B' : IntegralModel ↥𝒪[F] F G'}
    {ψ : G' ⟶ G} {i' : M' ⟶ G'} {R' R₀ : Finset E} {b a : Submodule ℝ E}
    (C : CentralizerChambers N B' ψ j i' R' R₀ b a)
    (φ : M.ChamberIsometry t e h U C) (z : RationalLie.Space M.G)
    (hz : stabilizer (rationalPoints G) (Lie.targetMapLinear j F z) ≤ (rationalPoints.map j).range)
    (m : OrbitMeasure N (Lie.targetMapLinear j F z)) (f : RationalLie.Space G → ℂ) :
    M.integral t e h U C.ambient z hz m f =
      weightedLieIntegral F (rationalPoints G) (Lie.targetMapLinear j F z) m.ν volume
        (C.ambient.vertices C.vertexMap _ hz) f := by
  unfold Chart.integral weightedLieIntegral arthurIntegral arthurIntegrand
  congr 2
  funext q
  refine Quotient.inductionOn q fun g => ?_
  rw [LocalParabolics.weight_vertices, LocalParabolics.weight_vertices,
    C.ambient.weight_vertex_isometry C.vertexMap (M.project t e h U) φ.isometry
      φ.vertexMap_eq g]

end Facet

end Langlands.Endoscopy.Weighted
