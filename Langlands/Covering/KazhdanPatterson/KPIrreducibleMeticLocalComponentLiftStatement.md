# Local lifts for cuspidal components with an irreducible metic witness

`Langlands.KazhdanPatterson.IsKPIrreducibleMeticLocalComponent n S v ev`
asks for one representation `τ` of the general linear group over the completion
for the adic absolute value. It must satisfy all three conditions.

* Restriction along the matrix map induced by `ev` makes `τ` a local component
  of the cuspidal realization `S` at the finite place `v`.
* `IsKPMeticRepresentation n τ` holds. Thus `τ` is equivalent to a normalized
  parabolic induction from irreducible essentially square-integrable blocks
  whose scalar characters are trivial on the local `n`-th roots of unity.
* `τ` itself is irreducible.

`IsKPIrreducibleMeticLocalComponent.toMetic` keeps the same witness and drops
the last conjunct to prove `IsKPMeticLocalComponent n S v ev`.

## Why the product matters

The distinction arises from `IsCuspidalRealizationLocalComponent`. It requires
a nonzero intertwiner and that the images of the intertwiners span the target.
Precomposing with a surjective intertwiner preserves each image and therefore
both conditions. This test can see an inducing product through an irreducible
quotient. The block hypotheses in `IsKPMeticRepresentation` impose
irreducibility on each block individually. The additional conjunct imposes
irreducibility on the entire product. No converse to `toMetic` or
counterexample to the original lift statement is asserted here.

## Existence statement

`KPIrreducibleMeticLocalComponentLiftStatement` replaces just the premise
`IsKPMeticLocalComponent` in `KPMeticLocalComponentLiftStatement` by the
predicate above. Let `K` be a number field containing a primitive `n`-th root
of unity, with `n > 0`, compact adele quotient and rank `r' + 1 ≥ 2`. Take
any integer twist `c`, central Steinberg kernels at all places and coefficient
homomorphisms sending the Steinberg defects to the inverse place pairings.
Fix a finite place `v`, an injective complex character `ε` of `μ_n(K)` and a
bicontinuous ring isomorphism `ev` of the two completions fixing `K`.

For every cuspidal realization `S` satisfying the new premise and every local
splitting datum `D` of the twisted cover, the statement asks for a linear
local component after transport and an irreducible genuine representation
of the cover satisfying `IsKPCharacterLift` with that component. This relation
includes admissibility and irreducibility on both sides and prescribes the
kernel action by the transport of `ε`. The existential conclusion allows a
new representative of the linear component.

This is a derived formulation of local existence motivated by Flicker and
Kazhdan, *Metaplectic correspondence* (1986), §27.3, p. 103. They discuss
relevance of cuspidal components, irreducibility for relevant representations
and the correspondence for relevant metic representations. Here the premise
uses the explicit inducing product and its irreducibility. The character
identity follows the convention of Zou, *Local metaplectic correspondence
and applications* (2023), §3.1, (3.2), with the determinant correction for
`c` described in `KPCharacterLift`. This module proves the forgetful
implication and states the existence assertion.
