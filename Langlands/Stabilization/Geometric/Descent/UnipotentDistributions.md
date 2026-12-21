# The full unipotent subspace

Arthur, *A stable trace formula II*, §1, pp. 11–12 and 16–17, takes the
unipotent part in the full distribution basis. `DistributionBasis.Dunip`
is the span in the test dual of the invariant vectors with trivial
semisimple class modulo the central torus. In particular the definition
allows vectors outside the orbital subset, including distributions with
derivatives in central directions. The narrower image from the derived
group on p. 16 is a separate construction. `SDunip` intersects this full
span with the annihilator of the stably null tests.

Within one semisimple part, `unipPart` takes the corresponding span in
the given subspace. `ΔEunipSupport` tests membership of the extended
basis vector in that span. By the support criterion for coordinates in a
basis, this is equivalent to every nonzero entry of its transfer row
having a unipotent invariant index. The embedding of coordinates in the
disjoint union simply attaches the part label. The inclusion of the
part into the test dual sends every generator into `Dunip`, so it does
the same for their span. For `Δunip`, the stable subset of these indices,
the kernel condition on the extended basis vector gives membership in
`SDunip`. These are local conditions before imposing global ellipticity.

## The identity in the quotient

`quotientClass_identity_iff` compares the orbit definition in the basis
with the identity conjugacy class in the corresponding quotient
component. A point mapping to the identity is in the image of the
central torus by the product kernel equality. The same holds for any
central translate of a conjugate. Conversely, expressing the inverse
of that point as a central element realizes any element in the orbit of
one by a translation alone. In particular the comparison holds with
the height restriction on conjugators. The identity section belongs to
the scheme-theoretic centre, whence all these invariant and extended
indices have central semisimple part.
