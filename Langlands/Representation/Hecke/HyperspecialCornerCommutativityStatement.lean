import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Reductive.Basic
import Langlands.Representation.Hecke.Corner
import Mathlib.NumberTheory.LocalField.Basic

/-!
# Commutativity of the unramified Hecke algebra of a hyperspecial subgroup

The proposition `Langlands.Hecke.HyperspecialCornerCommutativityStatement` states Getz–Hahn,
*An Introduction to Automorphic Representations* (2024), Theorem 5.5.2: for a connected
reductive group `G` over a nonarchimedean local field `F` and the image `K` of the integral
points of a model of `G` over `𝒪[F]` with connected reductive special fibre (a hyperspecial
subgroup, Getz–Hahn Definition 2.4.4), the algebra of bi-`K`-invariant Schwartz–Bruhat
functions on `G(F)` under convolution is commutative. This file states the proposition and does
not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Hecke

/-- Getz–Hahn Theorem 5.5.2: for every model `M` over `𝒪[F]` with connected reductive special
fibre of a connected reductive group `G` over a nonarchimedean local field `F`, every compact
open subgroup `K` of `G(F)` (rational-point topology) whose underlying subgroup is the
integral-point image `M.integralPoints`, and every Haar measure `ν` on `G(F)`, the Hecke corner
`HeckeAlgebra.Corner ν K hK` of bi-`K`-invariant Schwartz–Bruhat functions is commutative. -/
def HyperspecialCornerCommutativityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G),
    IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    haveI : IsAffineHom G.X.hom := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI : Smooth G.X.hom := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    haveI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : MeasurableSpace (rationalPoints G) := borel (rationalPoints G)
    haveI : BorelSpace (rationalPoints G) := ⟨rfl⟩
    ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
      K.toSubgroup = M.integralPoints →
      ∀ (ν : Measure (rationalPoints G)) [ν.IsHaarMeasure],
        ∀ f g : HeckeAlgebra.Corner ν K hK, f * g = g * f

end Langlands.Hecke
