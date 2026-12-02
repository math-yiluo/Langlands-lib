# The generic monodromy of a finite direct image

Module `Langlands.Correspondence.Laumon.FinitePushforwardMonodromy`.

## Statement

`Langlands.Henniart.Laumon.FinitePushforwardGenericMonodromyStatement` (universe `u`). This
module states it and does not prove it.

Hypotheses (those of `FinitePushforwardSwanStatement` in
`Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`):

* `k`: a finite field; `ℓ`: a prime with `ringChar k ≠ ℓ`.
* `X`, `Y`: smooth integral curves over `k` (smooth of relative dimension one, locally of
  finite type, separated, quasi-compact, integral).
* `f : Y ⟶ X`: finite (`IsFinite f.left`), sending the generic point to the generic point
  (`hgen`), with `K(Y) / K(X)` separable for the algebra structure
  `(f.left.functionFieldMap hgen).hom.toAlgebra`. The extension is finite
  (`AlgebraicGeometry.Scheme.Hom.finiteDimensional_functionField` of weil-conjectures), so the
  range of `galoisTransportHom τ hτ` has finite index.

The statement quantifies over:

* `τ : SeparableClosure K(Y) ≃+* SeparableClosure K(X)` with `hτ`: `τ` is the identity on `K(X)`;
* a constructible complex `K` on `Y` and an integer `i`;
* a nonempty open `U ⊆ X` on which `𝓗^i(f_! K)` is lisse (`hU`), where `f_!` is
  `boundedConstructibleLowerShriek ℓ f` and `𝓗^i` is `curveCohomologySheaf`;
* a nonempty open `V ⊆ Y` on which `𝓗^i(K)` is lisse (`hV`).

It asserts an equivalence of representations of `Gal(K(X)^sep/K(X))`
(`FiniteRepresentation.Equiv`) between

* `genericMonodromy X.left U ℓ ⟨_, hU⟩`, the generic monodromy of `𝓗^i(f_! K)|_U`, and
* `FiniteRepresentation.induceAlong (galoisTransportHom τ hτ) _ (genericMonodromy Y.left V ℓ ⟨_, hV⟩)`,
  the representation induced from the generic monodromy of `𝓗^i(K)|_V` along
  `σ ↦ τ σ τ⁻¹` (module `Langlands.Correspondence.Laumon.GaloisTransportEmbedding`).

## Mathematical content

A finite morphism has an exact direct image `f_! = f_*`, so `𝓗^i(f_! K) = f_* 𝓗^i(K)`.
Direct image along a finite morphism commutes with restriction to the generic point. Since `f`
is finite and `Y` is integral, the generic fibre of `f` is `Spec K(Y)`. The direct image along
`Spec K(Y) → Spec K(X)` of a sheaf with monodromy `M` has monodromy the representation induced
from `M` along `Gal(K(X)^sep/τ K(Y)) ⊆ Gal(K(X)^sep/K(X))`. The generic monodromy depends only
on the restriction of a sheaf to the generic point, so the statement holds for every choice of
the lisse opens `U` and `V`. Different `τ` give conjugate embeddings and isomorphic induced
representations.

In Raynaud, Séminaire Bourbaki 286 (`raynaud-1965-bourbaki-286-euler-poincare`), §4,
printed p. 134 (PDF p. 7), the proof of Lemme 1 uses the vanishing of `R^q f_* A'` for `q > 0`
under the finite normalization map `f : C' → C`, with `A'` a constructible `ℓ`-torsion sheaf.
In the proof of Lemme 2, the extension of function fields is finite Galois with group `G`
and `A'` is a finite constant sheaf killed by `ℓ` with an action of `R = 𝔽_ℓ[G]`.
The geometric generic stalk of `A = f_* A'` is the induced `(G, R)`-bimodule `Hom(G, M')`,
where `M'` is the geometric generic stalk of `A'`. The action of `G` is by right translation
and commutes with the auxiliary `R`-action.
