# Bounded rational representatives in the elliptic orbital basis

James Arthur, *A stable trace formula I. General expansions*, §1,
pp. 16–19, and §2, p. 30, uses orbital classes modulo the central
torus and singles out classes with a bounded rational representative
and elliptic semisimple part. `Descent.RationalOrbit` gives sufficient
data to construct such an orbital class using the conventions of
`OrbitalClasses` and `DistributionBasis`.

Let $S$ contain the archimedean places. The data consist of a component,
a rational point $x$ and its semisimple part $s$, a Jordan decomposition
relation over the base and at every place in $S$, and compact subgroup
bounds on both points outside $S$. The central character on $S$ must
be trivial on the stabilizer of the localized conjugacy class of $s$,
where the conjugators belong to the height domain.

`GlobalCentralTorus.rationalAt_mem_domain` applies the product formula
in `GlobalKGroup.height_rationalAt_eq_one` from `KGroupCentreHeight`.
The localized rational point has height one, which belongs to the
height image of any central torus. The global component recovered from
its indices in $S$ agrees with the original component by `oneToOne`.
This proves domain membership for both $x$ and $s$.

`semisimpleClass` uses the stabilizer condition and the local
semisimplicity of $s$. `orbitalClass` uses the local Jordan relations
to attach that semisimple class to the orbit of $x$. Taking both the
central translate and the conjugator equal to one recovers each
localized representative in its orbit. Thus if $s$ is elliptic, the
rational pair itself witnesses `isGlobalElliptic`, and `mem_Γell`
follows by applying the orbital embedding of the given basis.

`DistributionBasis.invariant_ne_zero` follows from nonvanishing of each
basis vector in its submodule of the test dual. `vanishes_off_orbit`
uses the supplied orbital support property. These conclusions use the
chosen distribution basis and its normalization. They make no assertion
that such a basis exists for arbitrary test spaces, or that the attached
semisimple class is unique.
