# Independence of stable and weighted orbital sums

`Langlands.Endoscopy.StableOrbit.orbitalIndependence` proves `OrbitalIndependenceStatement`. The finite sum in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.7, Definition 1.7.1, p. 16, uses a pairing with $\kappa$ as its weight. Here the base point and an arbitrary complex weight on locally constant stabilizer cohomology stay fixed. The two families of representatives and measures must satisfy `IsTransported`.

For each rational class, `classIntegral_eq` uses the supplied measure-preserving measurable equivalence of left quotients. If $y'=ry$, its map on representatives sends $[a]$ to $[ra]$. The change of variables `MeasurePreserving.integral_comp'` puts the two integrals on the same quotient. Quotient induction reduces equality of the integrands to
$$
 f((ra)^{-1}y')=f(a^{-1}y).
$$
This argument uses the total Bochner integral and requires no additional integrability hypothesis. The construction of the quotient measures is separate.

Each family chooses a transporter representing the same rational class $c$. The formula in `parametrization` identifies both transporter invariants with the underlying stabilizer class of the image of $c$ in the neutral fibre. Thus the weights agree as well. Summing the termwise equalities gives independence of the weighted and stable sums. With constant weight one, multiplication by one leaves precisely the stable sum.
