# Reading the rigid invariant in the cocenter

Fix a valid reductive object $X$ in characteristic zero with a cocenter
model $C$, a separable closure $K$ that is algebraically closed and a torus
family $i$. The two cocenter projections induce bijections on algebraic
fundamental groups. Thus the induced map of reductive torsion lattices is a
bijection by `mapTor_injective` and `mapTor_surjective`.
`Cocenter.identification` composes this map with the inverse comparison
`latticeEquiv` for the torus object and then the torus bijection $i$.
It identifies the reductive torsion lattice of $X$ with rigid cohomology of
its cocenter pair.

`Cocenter.invariant` maps a rigid class to the cocenter and then applies the
inverse of that identification. This construction is motivated by the
cocenter test for uniqueness of the reductive family. Equality of invariants
is equivalent to equality in rigid cohomology of the cocenter. Given a local
invariant and a canonical extension, `invariant_surjective` follows from
`Reductive.cocenter_surjective`, using simple connectivity of the source
derived group and injectivity of the distinguished central subgroup in
the cocenter.

`invariant_natural` assumes the Kaletha torus family properties. Map both
sides into the target cocenter lattice, where equality suffices by
`mapPlus_injective`. The two projection squares from `Cocenter.exists_maps`
allow the lattice and rigid maps to pass through the projections. The
formula `map_invariant` then reduces equality to `torus_read_natural`.
The conclusion is an equality in the full augmentation quotient so the
morphism needs no surjectivity hypothesis on fundamental groups.
