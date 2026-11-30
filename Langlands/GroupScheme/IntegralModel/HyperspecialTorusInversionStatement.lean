import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.NumberTheory.LocalField.Basic

/-!
# An automorphism preserving a hyperspecial subgroup and inverting a split torus of the model

The proposition `Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement`
states that for a connected reductive group `G` over a nonarchimedean local field `F` and a model
`M` of `G` over `𝒪[F]` with connected reductive special fibre, there are a maximal split torus `S`
of the model (a split `𝒪[F]`-torus with a closed embedding `j : S → M` whose generic and special
fibres are maximal split tori) and a continuous automorphism `θ` of `G(F)` (rational-point
topology) that maps `K = M.integralPoints` onto itself and inverts every point of `i(S(F))`,
where `i : S_F → G` is the generic fibre of `j`.

The classical source of such a `θ` is a Chevalley involution. For a split semisimple group
scheme with a pinned split maximal torus `T`, Conrad, *Reductive group schemes* (2014),
Exercise 7.3.6(i), constructs an involution that restricts to inversion on `T`. For a reductive
model, which over `𝒪[F]` is quasi-split, the same torus-inversion property comes from the pinned
Isomorphism Theorem (Conrad, Theorem 6.1.17): the pinned lift of the based root datum
automorphism `-w₀` descends to the model, and composing it with conjugation by the inverse of an
integral representative of `w₀` inverts a maximal torus of the model. The paired Markdown outlines
this construction. An automorphism with these properties is what Gelfand's proof of the
commutativity of the unramified Hecke algebra uses. This file states the proposition and does not
prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.GroupScheme.IntegralModel

/-- For a connected reductive group `G` over a nonarchimedean local field `F` and a model `M` of
`G` over `𝒪[F]` with connected reductive special fibre, there exist a split `𝒪[F]`-torus `S`
with a closed embedding `j : S → M` whose special fibre and generic fibre
`i = M.genericTorusMap S j` are maximal split tori, and a continuous group automorphism `θ` of
`G(F)` (rational-point topology) with `θ⁻¹(M.integralPoints) = M.integralPoints` and
`θ (i s) = (i s)⁻¹` for every `s ∈ S(F)`. -/
def HyperspecialTorusInversionStatement : Prop :=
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
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j : S.toGrp ⟶ M.group),
      IsSplitTorus S.toGrp ∧ IsClosedSubgroup j ∧
      IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) ∧
      IsMaximalSplitTorus (M.genericTorusMap S j) ∧
      ∃ θ : rationalPoints G ≃ₜ* rationalPoints G,
        θ ⁻¹' (M.integralPoints : Set (rationalPoints G)) = M.integralPoints ∧
        ∀ s : rationalPoints
            ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S).toGrp,
          θ (rationalPoints.map (M.genericTorusMap S j) s) =
            (rationalPoints.map (M.genericTorusMap S j) s)⁻¹

end Langlands.GroupScheme.IntegralModel
