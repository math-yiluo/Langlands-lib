# Open and canonical integral splittings of the Kazhdan–Patterson cover

`KPLocalIntegralSplittingStatement` states Proposition 0.1.2,
Proposition 0.1.3 and the uniqueness in its remarks. Let \(F\) be a
nonarchimedean local field containing a primitive \(n\)-th root of unity,
with \(n\geq 1\) and \(n\) nonzero in \(F\). The rank \(r\) is positive and
the determinant parameter \(c\) is arbitrary. Use the arithmetic
Hilbert symbol \(H\) or its inverse consistently. The concrete cocycle
`steinbergKPCocycle` uses the central kernel of the type A Steinberg
projection and a homomorphism to \(\mu_n(F)\) sending the torus defects
to \(H^{-1}\). Each coefficient has \(n\)-th power one.

The first assertion gives `LocalSplitData` for the actual projection of
that cocycle extension. Its base is an open subgroup of
\(\mathrm{GL}_r(\mathcal O_F)\), its lift is a group homomorphism and a
section there, and its local conjugation condition supplies the cover
topology. `LocalSplitData.topology` gives the locally compact, totally
disconnected group topology with locally homeomorphic projection.

The second assertion applies when \(|n|_F=1\) for the residue-normalized
absolute value. The base is the full integral subgroup. The lift
agrees with the section of the normalized cocycle on the integral
diagonal and permutation subgroups, and uses the canonical lift on the
integral upper-unipotent subgroup. These are the three restrictions in
`IsKPNormalizedIntegralSplitData`. They determine a unique such lift
because the three subgroups generate the integral general linear group.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), §0.1, Proposition 0.1.2, pp. 42–43 (PDF pp. 9–10),
  and Proposition 0.1.3 and its remarks, p. 44 (PDF p. 11).
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
  Publ. Math. IHÉS 35 (1968), Chapter III, §§10–11, including pp. 54–56
  (PDF pp. 50–52), for the local topological extension and the
  prime-to-residue-characteristic splitting on integral points.
  [DOI 10.1007/BF02698923](https://doi.org/10.1007/BF02698923)
