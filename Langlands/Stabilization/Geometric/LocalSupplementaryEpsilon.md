# Supplementary epsilon at a finite place

Arthur, *A stable trace formula III*, pp. 26, 30 and 35–39, treats the
nonprincipal row of Proposition 3.1(b′) for a globally elliptic datum
\(M'\) of \(M\). `SupplementaryDatum` fixes a relevant elliptic global
datum `d` outside the principal class and its realization `loc` as a
local weighted datum `e`. The local Weil identification and the
equivalence of representatives belong to `LocalizedLevi`.

Write \(U\) for the supplementary distribution \(S_M^G(M'_v,\cdot,\cdot)\).
For a given subspace \(S\) of invariant test classes,
`Realizes` requires (3.2′) on all stable geometric arguments and a zero
map at nonelliptic localizations. `realizes_iff_basis` gives exactly the
criterion on any basis of that geometric space, by bilinearity of the
finite height pairing. `unique` uses separation by the regular evaluations.
The intended \(S\) is the image of \(\mathcal H^0\), without an instability
condition. `AuxiliaryHeight.RepresentsStableRow.comp` gives the identity on
tests by composition with their class map into \(S\).

There are two constructions with this specification.

* `nonelliptic` takes the proper Levi descent presentation of
  `LocalNonelliptic`, including its ordinary and smaller stable formulas,
  and the two supplementary equations. The comparison on earlier triplets
  gives \(U=0\). `LocalizedLevi.elliptic_iff` transports failure of
  ellipticity back to `d.localize`. The zero map lies in the indicated
  full central orbital subspace with zero constant terms.
* `exists_elliptic` takes an individual Levi row of the local comparison
  system. Its ambient transfer data ensure local ellipticity. Arthur's
  equations, with matching smaller rows, identify \(U\) with
  `individualDifference` on every stable geometric argument. In particular
  they identify the regular rows of the compact recursion, including the
  central character law. `exists_individual_epsilon` then constructs the
  almost compact class and the compact class \(c(f)\). The former has the
  full central character and zero stable constant terms for the specified
  family of Levi restrictions. Its defining equation on singular arguments
  gives `Realizes`. Applying `pairing` to
  \(c(f)=\epsilon(f)+\theta_M(f)\) gives (3.9) after evaluation at every
  stable geometric distribution.

In the elliptic case the hypotheses include the germ formula on a
separating set, the compact modification with its support bound on a
section of the heights, the character laws, and the induced descent
diagrams. `germsOn_of_individual` and `germsOn_of_matching` give two
ways to obtain the germ formula from independent expansions. To get full
cuspidality the chosen family of restrictions must cover the proper Levis.
The local induction hypotheses include comparison on selected rows for
earlier triplets and for strictly larger Levi subgroups in the same
triplet \(t\). The latter clause allows cancellation of intermediate
Levi terms as in (3.6). Both theorems leave comparison at the original
pair \((t,L)\) open.

The full central targets in `nonelliptic` and `exists_elliptic` use
`H.HeightComparison D`. The projected height distinguishes full
height fibres up to a finite number of classes modulo the kernel.
