# Zuckerman's tensoring functor on pairs of actions

Module `Langlands.Representation.RealReductive.TensoringFunctor`, namespace
`Langlands.RealReductive`. The module is the item D4.3′ of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP4).

Let `K` be a group and `L` a complex Lie algebra. A *pair of actions* on a complex vector space
`X` is a representation `ρ_X : Representation ℂ K X` together with a morphism of complex Lie
algebras `π_X : L →ₗ⁅ℂ⁆ Module.End ℂ X`. This is the form of the Library's `(𝔤, K)`-modules:
`Langlands.Archimedean.HarishChandraPair.IsGKModule` is a predicate on such a pair, and for a
real reductive group `R` the Harish-Chandra module of a representation is such a pair with
`K = R.maximalCompact` and `L = R.complexLieAlgebra`. The definitions of the module need neither
the group `R` nor the module axioms, and are stated for every group `K` and complex Lie algebra
`L`. For `L = R.complexLieAlgebra` the centre `Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)`
used below is `R.envelopingCenter` by definition (module
`Langlands.Representation.RealReductive.LieAlgebra`).

## Definitions

- `tensorKRepresentation ρ_X ρ_F : Representation ℂ K (X ⊗[ℂ] F)` is Mathlib's
  `Representation.tprod`, acting by `ρ_X(k) ⊗ ρ_F(k)` (`tensorKRepresentation_tmul`).
- `tensorLieAction π_X π_F : L →ₗ⁅ℂ⁆ Module.End ℂ (X ⊗[ℂ] F)` sends `Y` to
  `π_X(Y) ⊗ 1 + 1 ⊗ π_F(Y)` (`TensorProduct.map`), so `Y` acts on `x ⊗ f` by
  `π_X(Y) x ⊗ f + x ⊗ π_F(Y) f` (`tensorLieAction_tmul`). The proof that it preserves brackets
  checks the identity on pure tensors: the cross terms `π_X(Y) x ⊗ π_F(Z) f` cancel in the
  commutator.
- `generalizedEigenspace π χ : Submodule ℂ V`, for `π : L →ₗ⁅ℂ⁆ Module.End ℂ V` and a function
  `χ` on the centre `Z(L)` of `U(L)`, is the intersection over `z ∈ Z(L)` of Mathlib's maximal
  generalized eigenspaces `maxGenEigenspace (π(z)) (χ(z))`, with `π` extended to `U(L)` by
  `UniversalEnvelopingAlgebra.lift ℂ π`. `mem_generalizedEigenspace`: `v` lies in it if and only
  if each `z ∈ Z(L)` has `(π(z) − χ(z))ⁿ v = 0` for some `n` (depending on `z`).
- `IsTensoringImage ρ π ρ_X π_X ρ_F π_F χ`, for a pair `(ρ, π)` on `V`: there is an injective
  linear map `T : V → X ⊗ F` with `T(ρ(k) v) = (ρ_X ⊗ ρ_F)(k) T(v)` and
  `T(π(Y) v) = (π_X ⊗ 1 + 1 ⊗ π_F)(Y) T(v)` for all `k`, `Y`, `v`, whose range is
  `generalizedEigenspace (tensorLieAction π_X π_F) χ`. So `(ρ, π)` is isomorphic to the
  generalized eigenspace of `χ` in `X ⊗ F` with the restricted actions.

The definitions make sense for all pairs, and for every `F`. In the applications `F` is
finite-dimensional, as in Knapp's construction. When the generalized eigenspace is not stable
under `ρ_X ⊗ ρ_F`, no map `T` exists and `IsTensoringImage` is false. The predicate does not
assume that stability.

## Comparison with Knapp (not proved here)

In Knapp's setting of §X.9, `G` is a connected real reductive group, so `K` is connected and
`Ad(k)` fixes `Z(𝔤_ℂ)` for every `k ∈ K`. The action of `Z(𝔤_ℂ)` then commutes with that of
`K`. On a Harish-Chandra module `V` (finitely generated and admissible), `Z(𝔤_ℂ)` acts locally
finitely, each generalized eigenspace is `K`-stable, and `V` is the direct sum of them (Knapp
1986, Proposition 10.41, printed p. 375). There `generalizedEigenspace π χ` is Knapp's `p_χ V`.
For `X` a Harish-Chandra module and `F` finite-dimensional, `X ⊗ F` with
`tensorKRepresentation` and `tensorLieAction` is Knapp's `X ⊗ F` (printed p. 378), again a
Harish-Chandra module, and `IsTensoringImage` says that `V` is isomorphic to
`p_χ(X ⊗ F)`. With `χ = χ_λ`, `Re λ` and `μ` dominant for one common positive system, `F`
irreducible of lowest weight `−μ` and `X` of infinitesimal character `χ_{λ+μ}`, this is Knapp's
`ψ_λ^{λ+μ}(X) = p_λ[X ⊗ F_{−μ}] p_{λ+μ}` (printed p. 378).

Without the connectedness hypothesis a generalized eigenspace need not be `K`-stable. On the
standard complex representation of `O(2)`, the generator `J` of the abelian Lie algebra acts
with eigenvalues `i` and `−i`, the character with `χ(J) = i` selects one line, and a reflection
in `O(2)` exchanges the two lines. For such pairs the definitions are not compared with Knapp's
functors.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, §X.9, printed pp. 374–379: Proposition 10.41 (printed
  p. 375), the decomposition of a Harish-Chandra module by generalized infinitesimal
  characters; printed p. 378, the functors `p_λ`, `(·) ⊗ F`, `φ` and `ψ`.
