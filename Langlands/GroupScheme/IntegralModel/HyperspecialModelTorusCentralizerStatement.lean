import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Torus.Maximal
import Mathlib.NumberTheory.LocalField.Basic

/-!
# The centralizer of a maximal split torus of a hyperspecial model

The proposition `Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement`
concerns a connected reductive group `G` over a nonarchimedean local field `F`, a model `M` of
`G` over `𝒪[F]` with connected reductive special fibre, so that `K = M.integralPoints` is a
hyperspecial subgroup of `G(F)`, and a maximal split torus of the model: a split `𝒪[F]`-torus
`S` with a closed embedding `j : S → M` whose special fibre and generic fibre
`i = M.genericTorusMap S j` are maximal split tori. It states that every point of `G(F)`
centralizing `i` is `k · i(s)` with `k ∈ K` and `s ∈ S(F)`; that is, the group `Z(F)` of
rational points of the centralizer `Z` of `i(S_F)` is `(Z(F) ∩ K) · i(S(F))`.

The statement is derived from two classical facts. The centralizer of `S` in the model is a
maximal torus `T` of the model, so `Z = T_F` splits over an unramified extension of `F`, its
group of integral points `T(𝒪[F]) = T(F) ∩ K` is the greatest compact subgroup of `T(F)`
(Getz–Hahn, *An Introduction to Automorphic Representations* (2024), Lemma B.5.2), and the
maximal split subtorus of `T_F` is `i(S_F)`. For such a torus the inclusion of its maximal split
subtorus `T_d` induces `T_d(F)/°T_d(F) ≅ T(F)/°T(F)`, where `°` denotes the greatest compact
subgroup (Borel, *Automorphic L-functions* (1979), 9.5). This file states the proposition and
does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.GroupScheme.IntegralModel

/-- For a connected reductive group `G` over a nonarchimedean local field `F`, a model `M` of
`G` over `𝒪[F]` with connected reductive special fibre, and a split `𝒪[F]`-torus `S` with a
closed embedding `j : S → M` whose special fibre and generic fibre `i = M.genericTorusMap S j`
are maximal split tori, every point `z ∈ G(F)` centralizing `i` can be written
`z = k · i(s)` with `k ∈ M.integralPoints` and `s ∈ S(F)`. -/
def HyperspecialModelTorusCentralizerStatement : Prop :=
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
    ∀ z ∈ centralizerPoints (M.genericTorusMap S j),
      ∃ k ∈ M.integralPoints, ∃ s : rationalPoints
          ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S).toGrp,
        z = k * rationalPoints.map (M.genericTorusMap S j) s

end Langlands.GroupScheme.IntegralModel
