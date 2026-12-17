# Conjugating regular toral vectors into the Kostant section

Module: `Langlands.Ngo.CameralConjugator`.

Setting: `k` a field, `G` an affine group scheme over `Spec k` with split pinning `p`,
`b` an action of `G` on its Lie algebra scheme representing the adjoint action, `χ` a
characteristic map for `p` and `ε` a Kostant section of `χ`. Write `B` for the toral
algebra `toralAlgebra k (characterLattice p.torus)` (functions on the Lie algebra of the
torus), `R = toralInvariants k p.rootDatum` (its Weyl invariants) and `d` for the root
discriminant `rootDiscriminant k p.rootDatum`.

## Statements

- `toralVector_map`: the tangent vector of `G` attached to a toral tangent vector is
  compatible with base change `f : A →ₐ[k] B` of the test algebra.
- `IsToralTangent.map`: if `ξ` has tangent coordinates `x : B →ₐ[k] A`, then its image
  under `f : A →ₐ[k] A'` has coordinates `f.comp x`.
- `range_toralVector_subset_lieRegular`: if `ξ` has coordinates `x` with `x d` a unit,
  the `A`-point of the Lie algebra given by `ξ` factors through the regular open
  `lieRegular p b`.
- `exists_faithfullyFlat_regular_conjugator`: for every `A`-point `v` of the Lie algebra
  that factors through the regular open `lieRegular p b`, there are a faithfully flat
  `k`-algebra map `f : A →ₐ[k] A'` and `g ∈ G(A')` with `g · f(v) = ε(χ(f(v)))` for the
  action `b`; that is, after a faithfully flat extension every regular element is
  conjugate to the Kostant section point with the same characteristic image.
- `exists_faithfullyFlat_conjugator`: under the hypotheses of
  `range_toralVector_subset_lieRegular` there are a faithfully
  flat `k`-algebra map `f : A →ₐ[k] A'` and `g ∈ G(A')` with
  `Ad(g) (f ξ) = ε (f ∘ x|_R)`; that is, after a faithfully flat extension the regular
  toral vector is conjugate to the value of the Kostant section at its image in the
  invariant quotient.

This is the fpqc-local form of the statement that, over the regular semisimple locus,
every element of the Cartan subalgebra is conjugate to the Kostant section point with
the same characteristic polynomial (Ngô, *Le lemme fondamental pour les algèbres de
Lie*, 2.4).

## Proof

`toralVector_map` is `lieKernelTarget_map` for the inclusion of the torus.
`IsToralTangent.map` uses the natural tangent-coordinate equivalence from
`toralTangent` and its uniqueness (`IsToralTangent.unique`).

For `range_toralVector_subset_lieRegular`, `IsCharacteristicMap.regularSemisimple_toral_iff`
shows the point lies in the regular semisimple open `lieRegularSemisimple p χ` exactly when
`x d` is a unit, and `lieRegularSemisimpleProof` places that open inside `lieRegular p b`.

For `exists_faithfullyFlat_regular_conjugator`, `regularOrbit` gives that the orbit map
`G × Spec R → Lie`, `(g, c) ↦ Ad(g) ε(c)`, restricted to the regular open, is smooth and
surjective onto it. Pull it back along `v`, viewed as a point of the regular open. The orbit map is a morphism between affine schemes, so its corestriction to the
regular open is an affine morphism (`IsAffineHom.of_comp`); hence the pullback `P` is
affine. Smoothness and surjectivity pass to `P → Spec A`, so
`A' = Γ(P)` is faithfully flat over `A`
(`flat_and_surjective_SpecMap_iff`). The first projection gives
`(g₀, c) ∈ (G × Spec R)(A')` with `g₀ · ε(c) = f(v)`. Composing with `χ`, which is
invariant under the action and satisfies `χ ∘ ε = id`, identifies `c` with `χ(f(v))`
(`sectionOrbit_comp_of_invariant`). Then `g = g₀⁻¹` works.

`exists_faithfullyFlat_conjugator` applies this to the point `v` given by `ξ`, which lies
in the regular open by `range_toralVector_subset_lieRegular`. Since `b` represents the
adjoint action, `g · f(v)` is the point given by `Ad(g)(f ξ)`, and `χ(v) = x|_R` by
`IsCharacteristicMap.toral_eq`.
