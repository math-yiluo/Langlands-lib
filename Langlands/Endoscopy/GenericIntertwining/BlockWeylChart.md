# Inversion coordinates for the GL Weyl quotient

For a block permutation $\sigma$, let $I_\sigma$ index all matrix entries
in its inverted pairs of blocks. Let $N$ and $N'$ be the source and target
radicals and $w$ the signed lift of $\sigma$. `weylChart` is a homeomorphism

$$
 F^{I_\sigma}\simeq (wNw^{-1}\cap N')\backslash N',
 \qquad x\longmapsto [n_\sigma(x)],
$$

where $n_\sigma$ is `inversionRadical`. First reindex the entries by the
inversion roots of the permutation of matrix indices. The inverse of
`inversionCoordinates` constructs the corresponding element of the inversion
subgroup. `inversionQuotientChart` then projects its conjugate to the
standard quotient. Undo the conjugation of quotients with `quotientConj`.
The description on points follows from `inversionQuotientPoint_eq` and the
definition of `inversionQuotientPoint`. Taking the matrix associated with
the inverse coordinates gives `weylSection`, and `weylSection_mk` proves
that projection gives back the original coset.

For any Borel measure $\mu$ on the field, `measurePreserving_weylChart`
identifies the pushforward of the product of the copies of $\mu$ with
`weylMeasure`. The two maps in that measure's definition are measurable by
the chart factorization, so pushforwards compose. Applying the inverse
measurable equivalence also gives the reverse change of variables. Thus a
σ-finite $\mu$ gives a σ-finite quotient measure.

This chart gives explicit representatives and measure coordinates for
factoring the GL integral of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§1.7 and 2.3. Its construction uses the Library's
block inversion coordinates and the two quotient conventions.
