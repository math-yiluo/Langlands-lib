# Assembling the continuation on compact-finite sections

The module proves `kpEisensteinContinuationKFiniteProperties_of_continuations`. This is a
conditional form of the first part of Kazhdan–Patterson, *Metaplectic forms*, §II.1,
Theorem II.1.3, p. 111. It adapts the argument of `KPEisensteinContinuationAssembly` to
sections finite under the archimedean compact subgroup. It uses the same restricted-product
cover data as `KPEisensteinContinuationKFiniteProperties`, with finite coefficient group and
an additive Haar measure of covolume one.

## Inputs

`kpEisensteinKFiniteSections` is the set `S ω` of sections in `kpEisensteinSections` whose
right translates by the preimage of the standard archimedean compact subgroup have
finite-dimensional complex span. This spells out the restriction in
`KPEisensteinContinuationKFiniteProperties` using `IsInfiniteSubgroupFinite`.

The hypotheses have the form of Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (5),
with common regular domains for the indicated families. They are assumptions on this cover,
including the domain uniformity. For each admissible character `ω` with real exponent `l`,
they require the following data and identities.

* `hE` gives continuations of the Eisenstein series for all `f ∈ S ω`, meromorphic at each
  evaluation point with one regular domain for all these sections and points.
* `hM` gives the analogous continuations of the normalized intertwining integrals for each
  permutation `w` and conjugate character `ω₁`, with values in `S ω₁` on their domain.
* `hFE` gives the Eisenstein functional equation for any such continuations at regular
  parameters for which the permuted parameter belongs to the domain of the target family.
* `hCoc` gives the corresponding composition identity for every pair `w, w'`. The second
  intertwiner has one domain for all inputs in `S ω₁`.

## Proof

The proof chooses families for each character and exponent, using uniqueness of the real
exponent and the canonical Weyl conjugate to index them by characters and permutations.
The functions `kpContinuedEisensteinSeries` and `kpContinuedIntertwining` take the chamber
values throughout the dominant chamber and the chosen continuations elsewhere. The gluing
lemmas in `KPEisensteinChamberGluing` apply to each section by forgetting its additional
finiteness. They prove meromorphy and equality with the chosen continuations on their domains.
The flat family through a given section is unique, so the formulas hold for every such family.
The formula for the integral restores the height factor of the permuted parameter.

The zero section belongs to `S ω` since its translates span the zero subspace. Evaluating
meromorphy for this section at the identity shows that each domain is open and dense. For
each character take the intersection of the Eisenstein domain with the finitely many
intertwiner domains, one for each permutation. Meromorphy restricts to that open dense set.

At a parameter there, the glued intertwiner equals the chosen one. In particular its value
belongs to the restricted conjugate section space by `hM`. When the permuted parameter is
regular for the conjugate character, both sides of each identity can therefore be rewritten
using the chosen continuations. Applying `hFE` and `hCoc` gives the two equations without
any further translation of a section or continuation of a composite.
