# Compact subgroup factorizations for Weyl integrals

`RationalWeyl.Level i K` assumes a connected reductive group over a
nonarchimedean local field, a maximal split torus `i`, and an open subgroup
`K` with relative Weyl representatives and parabolic factorizations for
one generic cocharacter. The name refers to the subgroup used in a volume
calculation. Compactness is not needed in this formulation.

For a lift from $\chi$ to $\psi$ with representative $a$, assume
$\alpha=a\chi a^{-1}$ and $\psi$ factor through `i` (`OnTorus`).
`levi_moved` computes the Levi points of $\alpha$ by conjugation.
`centralizer_eq` upgrades the resulting equality of Levi points to equality
of the centralizer subgroup functors using
`dynamicCentralizer_eq_of_rationalPoints_eq`. Equal centralizers imply equal
zero sets of the root pairings. Thus `specialCompactSplitsAlong` applies
at the given level, yielding `RationalWeyl.splitsAlong`.

`factors_at_level` uses the order of factors in `SplitsAlong.second`.
Every element of $K\cap N_\psi$ has the form $ku$, with $k$ in the
quotient kernel and $u$ in $K\cap N_\psi\cap N_{-\alpha}$.
`reverse` gives the lift with inverse representative for comparisons
in the other direction.

These lemmas give a group-theoretic criterion for computing the measure
of the quotient patch from root coordinates, for the Haar measures and
intertwining integrals in AGIKMS, arXiv:2410.13504v3, §1.2 p. 17,
§1.7 pp. 23–24 and §2.3 p. 41. They leave the Haar scale unspecified.
