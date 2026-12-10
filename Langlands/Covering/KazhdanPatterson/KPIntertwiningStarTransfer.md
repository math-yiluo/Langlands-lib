# Finite transfer of standard intertwining integrals from star sections

`KPIntertwiningStarTransferStatement` uses the Stone–von Neumann and
factorizable section comparisons for a cover over the tame linear level.
The finite coefficient group has a faithful inducing coefficient character.
The rational power-center subgroup is maximal abelian in the adelic torus,
the power-center preimage lies in its center, and the tame integral
centralizer decomposes into the power center and the lifted integral torus.

For a nonzero Eisenstein section, an inducing exponent, and a Weyl element,
there is a single star average for the whole flat family. The average uses
an invariant probability measure on the source star quotient. Given an
additive Haar measure on the adeles with covolume one and an evaluation
point, a finite set of rational diagonal elements works throughout the
dominant convergence chamber. The standard intertwining integral of the
original flat family is the sum of the standard integrals of the flat star
average evaluated at those rational translates.

The proof chooses a factorizable torus and extends the inducing character
to a star character using a point where the section is nonzero. Weyl
conjugation gives the target torus and character. The global
Stone–von Neumann comparison supplies an invariant probability measure on
the target quotient, and the inverse Weyl quotient map pulls it back to the
source. `kpAdelicStarDatum` supplies the output torus datum used by
`kpNormalizedIntertwiningTransfer` to invert the target average on a common
finite set of rational cosets. The product formula makes the output height
constant on these rational translates. Multiplying the inverse sum by that
height and applying `kpSectionAverageNormalizedIntertwining` replaces each
summand by a standard integral of the flat source average.

This derives the finite transfer from the inversion of the star average
and its interchange with the standard intertwining integral in D. A.
Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, §II.1, pp. 109–110. The common finite set comes from the
uniform finite-level inverse.
