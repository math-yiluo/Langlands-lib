# Orbit isolation for a split induction

The theorem `Langlands.Endoscopy.Tempered.inducedOrbit` proves
`InducedOrbitStatement`. The proof has two independent parts: the orbit
conclusions come from the quotient-orbit theorem for germ expansions, and the
multiplicity bound at each occurrence comes from Bruhat heredity of Whittaker
functionals.

## Orbits

`inducedOrbit` unpacks the hypothesis `OrbitFiber f`: the map \(f\) is
continuous and invariant, and there are lower points \(z_j\) such that the fiber
\(C=f^{-1}(\{f(0)\})\) is the union of the regular orbits \(G\cdot x_a\) and the
lower orbits \(G\cdot z_j\), with the closed complements \(C\setminus G\cdot x_a\),
the separation of the regular orbits from each other and from the lower orbits,
and quotient integral formulas (`QuotientOrbital`) for every regular and lower
term. The set \(C\) is closed as the preimage of a point under a continuous map,
and the decomposition places every regular and every lower orbit in \(C\).

These are exactly the hypotheses of
`Langlands.Endoscopy.Generic.quotientOrbits` for the closed set \(C\). It returns
the orbital data `Orbital`, the invariance of every regular orbital distribution
and, at the chosen regular index \(a\), the facts that \(x_a\) lies outside the
supports of the other regular terms and of all lower terms. These give the
first two conjuncts of the statement and the two support exclusions of
`GermModel.AtOrbit`. The lattice conjunct of `AtOrbit` is the hypothesis
`WhittakerLattices` at \(x_a\) itself.

## Multiplicity at an occurrence

It remains to show that at each occurrence \((b,i)\) of `occurrenceFamily D`
any nonzero Whittaker functional spans the functional space of that summand.
The lemma `Langlands.Endoscopy.Tempered.Splitting.functional_line` reduces this
to the whole induction \(R_b\): it pulls each functional on a summand back along
the projection of the splitting \(D_b\), and this pullback is injective because
the projection has the inclusion as a section. So it suffices that a nonzero
functional space on \(R_b\) has dimension one.

The cell conditions `InducedWhittaker.Cells` supply the closedness, compact
covering, limit, kernel and Bruhat-geometry inputs of
`Langlands.Whittaker.bruhatHeredity`. With the smoothness of
\(\rho_b\circ q\), it gives a linear equivalence between the Whittaker
functionals of the Levi representation \(\rho_b\) for \((N,\xi)\) and those of
the normalized induction \(R_b\) for \((U,\chi)\). The equivalence transports
nontriviality from \(R_b\) to \(\rho_b\) and preserves dimension, so the
hypothesis that every nonzero Levi functional space has dimension one gives
dimension one for \(R_b\).
