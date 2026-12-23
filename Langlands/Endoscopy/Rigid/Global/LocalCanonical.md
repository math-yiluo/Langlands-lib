# The adelic condition with canonical local extensions

`placeInvariant` takes the Library's `finiteInvariant` at finite places
and `realInvariant` at infinite places. The finite invariant uses the
arithmetic Frobenius normalization. The infinite invariant takes zero
to zero and a nonzero class to $1/2$ in $\mathbb Q/\mathbb Z$.
`isLocalInvariant_placeInvariant` checks the local invariant predicate
by using the nonarchimedean local field structure at finite places and
the real or complex identification of the completion at infinite places.

`LocalExtensions.IsCanonical` requires the minus-one extension class at
every place, using `UExtension.IsCanonical` for these invariants. This
is the convention of Kaletha, *Rigid inner forms of real and p-adic
groups*, §§3.1–3.2, pp. 571–573. Under the local extension existence
statement, choice supplies a family with this property. Under the local
uniqueness statement, any two such families have equal adelic classes
by invariance under isomorphisms of the local extensions.

For a tower $S$, `BandH2.AdelicCondition` is the adelic requirement in
Kaletha, *Global rigid inner forms*, Proposition 3.5.2. It asks for a
family $W$ of canonical local extensions such that the image of the
global class $\xi$ in the cohomology of the adelic complex equals
`LocalExtensions.adelic W ι S`. The finite images of $\xi$ are a separate
requirement in that proposition.

Under the local uniqueness statement, `eq_adelic` gives the equality for
any family of canonical extensions. `exists_localizingMap` only needs an
extension at one place in addition to the adelic condition and local
uniqueness. Transporting a section at that place through an isomorphism
of canonical extensions preserves its factor set, so `AdelicShapiro.localizingMap`
applies for any global extension representing $\xi$. These implications
leave the local existence and uniqueness statements and the existence
of a suitable global class as separate mathematical questions.
