import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Torus.Relative
import Mathlib.NumberTheory.LocalField.Basic

/-!
# Isomorphisms of reductive integral models adapted to integral maximal tori

The proposition `Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoStatement` concerns
two connected reductive groups `G` and `H` over a nonarchimedean local field `F` and smooth
models `M` of `G` and `N` of `H` over `𝒪[F]` with connected reductive special fibres. Each model
carries an `𝒪[F]`-torus with a closed embedding whose special fibre is a maximal torus. If some
isomorphism `f : G ≅ H` carries the generic fibre of the first torus onto the generic fibre of
the second, through an isomorphism `τ` of their generic fibres, then the proposition asserts
that some isomorphism `f' : G ≅ H` with the same restriction `τ` to the tori extends to an
isomorphism of the models compatible with their generic identifications.

The proposition is an integral form of the Isomorphism Theorem for reductive group schemes
(Conrad, *Reductive group schemes* (2014), Theorem 6.1.17) combined with Galois descent from a
finite unramified extension of `F` splitting both tori. Over the integers of that extension the
two tori are split maximal tori and the generic isomorphism `f` identifies the root data; the
Isomorphism Theorem gives an isomorphism of the models inducing this identification, unique up
to conjugation by the adjoint torus, and the vanishing of unramified Galois cohomology of the
adjoint torus over the integers lets one choose it Galois-equivariant, so it descends to
`𝒪[F]`. The generic isomorphism `f'` may differ from `f` by such a conjugation, which is trivial
on the generic fibre of the torus, so the conclusion fixes only the restriction `τ`. The paired
Markdown outlines this route. This file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.GroupScheme.IntegralModel

/-- Let `G` and `H` be connected reductive groups over a nonarchimedean local field `F`, and let
`M` and `N` be smooth models of `G` and `H` over `𝒪[F]` with connected reductive special
fibres. Let `T` and `S` be `𝒪[F]`-tori with closed embeddings `i : T → M` and `j : S → N`
whose special fibres are maximal tori. If an isomorphism `f : G ≅ H` and an isomorphism
`τ : T_F ≅ S_F` of generic fibres satisfy `i_F ≫ f = τ ≫ j_F` (generic torus maps in the
generic groups), then there is an isomorphism `f' : G ≅ H` with `i_F ≫ f' = τ ≫ j_F` and an
isomorphism of integral models `M ≅ N` whose generic fibre is `f'`. -/
def ReductiveModelTorusIsoStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → IsConnectedReductive H →
    ∀ (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F H),
    M.IsSmooth → N.IsSmooth →
    IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj N.group) →
    ∀ (T S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])))
      (i : T.toGrp ⟶ M.group) (j : S.toGrp ⟶ N.group),
    RelativeTorus.IsTorus T.toGrp → RelativeTorus.IsTorus S.toGrp →
    IsClosedSubgroup i → IsClosedSubgroup j →
    IsMaximalTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map i) →
    IsMaximalTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) →
    ∀ (τ : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T ≅
        (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S) (f : G ≅ H),
    M.genericTorusMap T i ≫ f.hom = CommGroupScheme.groupHom τ.hom ≫ N.genericTorusMap S j →
    ∃ f' : G ≅ H, Nonempty (M.Iso N f') ∧
      M.genericTorusMap T i ≫ f'.hom = CommGroupScheme.groupHom τ.hom ≫ N.genericTorusMap S j

end Langlands.GroupScheme.IntegralModel
