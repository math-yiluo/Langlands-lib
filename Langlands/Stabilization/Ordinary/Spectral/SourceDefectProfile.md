# Linear Schwartz profiles for central weighted defects

Consider the distinguished-place term of Arthur, *A stable trace
formula III*, §4, proof of Lemma 4.3(a), pp. 54–56. Fix the admissible
representation with its prescribed character on the preimage of the
central subgroup, the additive total height $z$ on quotient coordinates
and a split `HeightFibre` $b$ away from the distinguished place.
`sourceDefectFibre` packages these with a representative $\phi$ at that
place. Use counting measure on the discrete coordinates, with measurable
singletons, and an s-finite locally finite measure on the continuous
kernel, as in `SourceFibreIntegral`.

`existsUnique_sourceDefectProfile` takes the conclusion of
`existsUnique_measuredSourceTrace` as input. In particular, on the
compact central `tests00` space there is a linear family of rapid
sequences $c(f)$. For every input $f$, the set of lifts with the
prescribed common regular orbital integrals is nonempty, and each
lift has trace sequence $c(f)$.

The theorem constructs a unique linear map $H$ from that space to
Schwartz functions on the total height space such that for every such
lift $\phi$, $H(f)(w)$ equals the product integral of the corresponding
`SourceFibre.integrand` at $w$. The proof uses the pointwise formula
$$
 H(f)(w)=\sum_x c(f)(x)\,b.\mathrm{profile}(w-z(x)).
$$
The zeroth absolute moment and boundedness of the compact profile give
absolute convergence. Any lift gives a Schwartz representative by
`SourceFibre.schwartz`. Pointwise linearity follows from summability
and linearity of $c$, with no need to choose lifts linearly.
`SourceFibre.integral_eq_value` identifies the formula with each
product integral. Existence of a lift for each $f$ implies uniqueness
by extensionality. The identification of the split coordinates and
measures with adelic data is an additional step in an application.
