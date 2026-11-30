import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.NumberTheory.LocalField.Basic

/-!
# Cartan decomposition at a hyperspecial subgroup relative to a split torus of the model

The proposition `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement` states the
covering part of Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem B.5.4. Let `F` be a nonarchimedean local field, `G` a connected reductive group over
`F`, and `M` a model of `G` over `𝒪[F]` whose special fibre is connected reductive, so that
`K = M.integralPoints` is a hyperspecial subgroup of `G(F)`. Let `S` be a split torus over
`𝒪[F]` with a closed embedding `j : S → M` whose generic and special fibres are maximal split
tori (a maximal split torus of the model in the sense of Getz–Hahn, Appendix B.5). Then every
element of `G(F)` lies in `K · i(S(F)) · K`, where `i : S_F → G` is the generic fibre of `j`.
This file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.BruhatTits.Cartan

/-- Getz–Hahn Theorem B.5.4 (covering part): for a connected reductive group `G` over a
nonarchimedean local field `F`, a model `M` of `G` over `𝒪[F]` with connected reductive special
fibre, and a split `𝒪[F]`-torus `S` with a closed embedding `j : S → M` whose special fibre and
generic fibre `i = M.genericTorusMap S j` are maximal split tori, every `g ∈ G(F)` can be written
`g = k₁ · i(s) · k₂` with `k₁, k₂ ∈ M.integralPoints` and `s ∈ S(F)`. -/
def HyperspecialModelTorusCartanStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (M : IntegralModel ↥𝒪[F] F G),
    IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))), IsSplitTorus S.toGrp →
    ∀ (j : S.toGrp ⟶ M.group), IsClosedSubgroup j →
    IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) →
    IsMaximalSplitTorus (M.genericTorusMap S j) →
    ∀ g : rationalPoints G, ∃ k₁ ∈ M.integralPoints, ∃ k₂ ∈ M.integralPoints,
      ∃ s : rationalPoints
          ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S).toGrp,
        g = k₁ * rationalPoints.map (M.genericTorusMap S j) s * k₂

end Langlands.BruhatTits.Cartan
