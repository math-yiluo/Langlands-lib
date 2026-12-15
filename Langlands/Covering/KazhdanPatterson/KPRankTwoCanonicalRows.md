# Canonical convolution rows on the adelic quotient

For a connected reductive group over a number field and a continuous compactly
supported function $f$ on its adelic points, `canonicalRow` assigns an $L^2$
vector $k_f(y)$ to a point of the canonical quotient. Its inner product with
$v$ evaluates the smoothing of $v$ by $f$ at any representative of $y$.
This is the descent of the Riesz vectors in `AdelicCanonicalL2Smoothing`.
The evaluation identity proves that the pullback is the original continuous
family of vectors. The quotient map therefore gives continuity after descent.

On a compact set $D$, the rows are bounded and hence square integrable by
finite volume. The almost everywhere formula for the integrated action gives
`canonicalRow_cutoff`. The discrete spectrum is invariant under the unitary
right action, so its orthogonal projection commutes with the integrated action
and its adjoint.

`canonicalRow_split` applies `cutoff_rows_split` to the integrated actions of
$f$ and $g$. If the discrete compression of $R(f)R(g)^*$ is trace class and
$D$ is compact and measurable, the integral of $\langle k_f(y),k_g(y)\rangle$
over $D$ equals the discrete cutoff trace plus the integral pairing the
projections of these vectors onto the orthogonal complement. This identity
precedes any spectral description of that complement.
