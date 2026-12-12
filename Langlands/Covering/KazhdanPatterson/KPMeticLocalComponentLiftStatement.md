# Local existence for a metic cuspidal component

`Langlands.KazhdanPatterson.KPMeticLocalComponentLiftStatement` states a local
input to the global correspondence. Let `K` be a number field containing the
`n`-th roots of unity and let `r = r' + 1 ≥ 2`. Take the central Steinberg
kernels and coefficient homomorphisms of `KPGlobalLiftStatement`, with torus
defects sent to the inverse of `kpNumberFieldPlacePairing`. The parameter `c`
is arbitrary. Fix a finite place `v`, an injective complex character `ε` of
`μ_n(K)` and a bicontinuous ring isomorphism `ev` between the two completions
at `v` which is the identity on `K`.

Suppose `S` realizes a cuspidal representation with `IsKPMeticLocalComponent`
at `v`. For each local splitting datum `D` on the twisted cover at `v`, there
are a representation `τ` of `GL_r(K_v)` and a genuine representation `τt` of
the cover with the following properties.

* After restriction along `GL_r(ev)`, `τ` is a local component of `S` in the
  sense of `IsCuspidalRealizationLocalComponent`.
* `IsKPCharacterLift` holds for `τt` and `τ` with the topology from `D` and
  the transport of `ε` to `μ_n(K_v)`. This includes irreducibility and
  admissibility of both representations.

## Origin and scope

This is a derived formulation of local existence as used in Flicker and
Kazhdan, *Metaplectic correspondence* (1986), §§27.3–28, especially p. 103.
The inputs there are the relevance of local components of cuspidal
representations and the correspondence for relevant metic representations.
The metic condition here uses the description by normalized induction from
essentially square-integrable blocks with central characters trivial on
`μ_n`, as in `KPGlobalLiftStatement`. Passing from that description to the
irreducible local component is part of the mathematical content. The
isotypic span condition alone does not demand that its source be irreducible,
so the conclusion quantifies over a representative of the component.

The local character formula uses Zou, *Local metaplectic correspondence and
applications* (2023), §3.1, (3.2), with the determinant correction to the star
map explained in `KPCharacterLift`. The statement is independent of the
choice of splitting datum in the sense that it asks for existence for each
such datum. It prescribes the action on the covering kernel and makes no
uniqueness claim or choice of a full covered central character. This module
states the input and supplies no proof of it.
