# Denominators of archimedean normalized intertwining presentations

`InversionDenominatorFor F S` states that for irreducible admissible blocks of
`GL_N(F)` and a permutation `σ` of the blocks, there is a presentation of the
normalized operator with denominator
`∏_{(i,j) ∈ inv(σ)} d_{ij}(z_i − z_j)`. Each `d_{ij}` is an entire function of
one complex variable and is not identically zero. This single denominator
serves every compact-finite vector. `InversionDenominatorStatement` gives the
real and complex cases with the respective parameter systems.

The denominator form comes from the rank-one construction of archimedean
intertwiners. `AdjacentPresentation` uses reciprocal Gamma factors in an
exponent difference to regularize the integrals for adjacent singleton
blocks. When principal-series inducing data are grouped into blocks, a
singleton inversion crossing two blocks has exponent difference equal to
the difference of the two outer parameters plus a constant. These factors
can therefore be grouped by the block inversions. The scalar in the
normalization has this same product form by `normalizingNumerator` in
`NormalizingFactor`. The statement asks for the resulting denominator on the
induced spaces of the given blocks, with the entire chart numerators and the
intertwining identities required by `MeromorphicFamily`.

An affine parameter map gives a usable pullback of this presentation
when the pulled-back denominator is nonzero somewhere. For each constant
pulled-back difference \(c\), the corresponding denominator factor
must have a nonzero value at \(c\). For a nonconstant affine difference \(L\), a zero
of order \(m\) at \(L(s)\) gives the affine factor
\((L(t)-L(s))^m\) times a holomorphic factor nonzero at \(s\).

In the segment diagram, condition (b) places the two entries of every
inversion of \(\sigma\) in distinct segments, so their difference
varies with the segment parameters. This gives a nonzero pullback for
the ambient \(\sigma\)-operator underlying \(N_\sigma\). A presentation
of \(N(\sigma w)\) along the segment parameters also needs to account
for differences within a single segment. In the diagram, one can
compose presentations for \(A_2\) and the ambient \(\sigma\)-operator
with nonzero pullbacks and then apply the cocycle identity. See
[Mœglin–Waldspurger, §I.8, p. 634 and §I.11, p. 640](https://www.numdam.org/articles/10.24033/asens.1595/).
