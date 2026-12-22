import Langlands.Endoscopy.Weighted.WeightFaceFactor
import Langlands.Endoscopy.Weighted.WeightFaceRestriction

/-! # The face sum of the weight with the factors of the faces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel MeasureTheory GMFamily
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj
open Classical

universe u w
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' M M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance weightFaceSumPointTop : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance weightFaceSumPointGroup : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance weightFaceSumPointMeas : MeasurableSpace (rationalPoints G) := borel _
local instance weightFaceSumPointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance weightFaceSumPointLocal : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

namespace CentralizerChambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {i : M ⟶ G} {i' : M' ⟶ G'} {R' R : Finset E} {b a : Submodule ℝ E}
  (C : CentralizerChambers B B' ψ i i' R' R b a)

/-- The face sum of Waldspurger 2009, §6.9, pp. 1806–1807 (after (13)), with the ambient
heights measured from `l₀ ∈ M(F)`: the sum over the faces `Q` of `(R', b)` of the restricted
weight of `Q` at `g'` times the factor `Φ_Q(g')` of the face. -/
def offsetFaceSum (K : Subgroup (rationalPoints G)) (l₀ : rationalPoints M)
    (s : rationalPoints G) (g' : rationalPoints G') : ℂ :=
  ∑ Q ∈ faces R' b, C.restrictedWeight g' Q * C.offsetFactor Q K l₀ s g'

section Volume

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

/-- **The integral of the weight as the face sum with the factors of the faces**
(Waldspurger 2009, §6.9, pp. 1806–1807, after (13)). Assume `SplittingAtZeroStatement`, that
`R'` is a root set with Levi space `b`, that `K` is an open compact subgroup, and the positivity
of the ambient heights at `ψ(g') s x` for `x ∈ K` and of the restricted heights at `g'`. Then for
every `l₀ ∈ M(F)`,
the integral over `K` of the weight `v^G_M(ψ(g') s x)` is `C.offsetFaceSum K l₀ s g'`. -/
theorem integral_weight_vertex_eq_offsetFaceSum (hS : SplittingAtZeroStatement.{w})
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (K : Subgroup (rationalPoints G))
    (ho : IsOpen (K : Set (rationalPoints G))) (hc : IsCompact (K : Set (rationalPoints G)))
    (l₀ : rationalPoints M) (g' : rationalPoints G') (s : rationalPoints G)
    (hpos : ∀ x ∈ K,
      IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * (s * x))))
    (hH : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g')) :
    ∫ x in (K : Set (rationalPoints G)), (arthurWeight volume
        (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ)
        ∂(RationalLie.groupHaar B) =
      C.offsetFaceSum K l₀ s g' := by
  have hmul : ∀ x, rationalPoints.map ψ g' * ((rationalPoints.map ψ g')⁻¹ *
      rationalPoints.map i l₀⁻¹ * rationalPoints.map ψ g' * s * x) =
      rationalPoints.map i l₀⁻¹ * (rationalPoints.map ψ g' * (s * x)) := fun x => by group
  have hint : ∀ x, (arthurWeight volume
      (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ) =
      arthurWeight volume (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' *
        ((rationalPoints.map ψ g')⁻¹ * rationalPoints.map i l₀⁻¹ * rationalPoints.map ψ g' * s *
          x))) :=
    fun x => by rw [hmul x, LocalParabolics.weight_vertex_mul]
  have hpos₁ : ∀ x ∈ (K : Set (rationalPoints G)), IsPositiveOrthogonalSet R' b (-C.ambientHeight
      (rationalPoints.map ψ g' * ((rationalPoints.map ψ g')⁻¹ * rationalPoints.map i l₀⁻¹ *
        rationalPoints.map ψ g' * s * x))) :=
    fun x hx => by
      rw [hmul x]
      exact C.isPositiveOrthogonalSet_ambientHeight_map_mul l₀⁻¹ _ (hpos x hx)
  simp_rw [hint]
  unfold offsetFaceSum offsetFactor
  exact C.integral_weight_vertex_eq_sum_restrictedWeight hS hR' hb (K : Set (rationalPoints G))
    ho hc g' ((rationalPoints.map ψ g')⁻¹ * rationalPoints.map i l₀⁻¹ * rationalPoints.map ψ g' * s)
    hpos₁ hH

end Volume

end CentralizerChambers

end Langlands.Endoscopy.Weighted
