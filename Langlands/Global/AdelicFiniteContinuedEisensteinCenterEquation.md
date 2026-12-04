# A common monic central equation for a finite family

## Statement

`FiniteContinuedEisensteinCenterEquationStatement` concerns a parabolic \(P = M U\) of a
connected reductive group \(G\) over a number field, with a parabolic root presentation. The
parabolic is proper (its image is not all of \(G\)), \(U\) is its geometric unipotent
radical, and multiplication \(M \times U \to P\) is an isomorphism. The compact \(K\) is
Iwasawa for \(P\) and maximal compact in \(G(\mathbb A)\), and the matrix representation
\(\rho : G \to \mathrm{GL}_N\) has \(N > 0\) and is a closed immersion of group schemes
(`IsClosedSubgroup rho`). The input is a finite family of square-integrable inducing forms
\(v_i\) for \(P\) with respect to \(K\) and \(\rho\) (\(\rho\) supplies the growth norm
in the automorphy condition), together with functions \(E_i(\lambda, g)\) and subsets
\(D_i\) of the complex parameter space. For every \(g\), the scalar function
\(\lambda \mapsto E_i(\lambda, g)\) is meromorphic in linear coordinates on the whole
parameter space, with \(D_i\) an open dense set on which it is holomorphic
(`IsMeromorphicInCoordinatesOn`); for fixed \(i\) the set \(D_i\) is the same for all
\(g\). Separately, for each \(i\) there is a threshold \(R\) such that \(E_i(\lambda)\)
equals the Eisenstein series of \(v_i\) at every \(R\)-regular parameter \(\lambda\).

It provides a real character-dual element \(C\) that is positive on the modulus character of
\(P\), a degree \(n\), and elements \(z_0, \dots, z_{n-1}\) of the centre \(Z\) of the
complexified archimedean enveloping algebra of \(G\). For \(\lambda \in \bigcap_i D_i\), each
\(E_i(\lambda)\) is smooth, and with \(\kappa = \langle \rho_P + \lambda, C\rangle\) the
operator \(\kappa^n + \sum_{j<n} \kappa^j z_j\) annihilates every smooth infinite slice of
every \(E_i(\lambda)\).

## Proof

`properParabolicPositiveModulusRay` gives a smooth split-central Levi ray whose logarithmic
direction \(C\) is positive on the modulus character, using properness. For each \(v_i\), the
Library theorem `continuedEisensteinCenterMonicEquation` with this ray gives a monic central
equation in \(\kappa\) that holds on every smooth infinite slice of the continued series
throughout its holomorphy domain, together with smoothness. Its scalar \(\kappa\) depends only
on \(P\), \(\lambda\) and \(C\), so it is the same for all members of the family.
`exists_monic_expression_of_finset_prod` writes the product of these monic operators as one
monic operator in \(\kappa\). On a slice of \(E_i(\lambda)\), the centre is commutative, so the
product can be written with the \(i\)-th factor acting first, and that factor annihilates the
slice.

## Sources

The single-series input is the Library's `continuedEisensteinCenterMonicEquation`, which
uses the Fréchet-valued meromorphic continuation of Bernstein and Lapid, *On the meromorphic
continuation of Eisenstein series* (2024), §8.6, printed pp. 225–226. The finite product is a
derived step. It supplies the proper side of an archimedean central-separation argument for
the generic vanishing step of Lapid's Proposition 5 (*On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, Clay Math. Proc. 13, 2011, §6, printed p. 323) and
its application on the Levi in §7, printed p. 324. Lapid's own proof of that step uses the
non-existence of invariant pairings between the induced representations.
