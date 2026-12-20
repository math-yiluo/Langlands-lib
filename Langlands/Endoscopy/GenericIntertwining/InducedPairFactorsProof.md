# Induction of Weil–Deligne spectral determinants

`Langlands.Endoscopy.GenericIntertwining.inducedPairFactors` proves
[`InducedPairFactors`](InducedPairFactorsStatement.md) in both universes.
For a pair \(A\) on \(W_L\) and its induction \(B\) to \(W_E\), it identifies
the Euler denominators of \(B\) and \(A\), those of their duals, and the
signed quotient corrections at every complex argument. This is the determinant
part of the induction comparison for restriction of scalars in AGIKMS §2.6,
as formulated in the statement. The ordinary Weil epsilon factor is separate.

## Induction on a subgroup

The proof first works with a finite-index subgroup \(S\) of a group \(G\).
Suppose the integer degree on \(G\) restricts to \(f>0\) times the degree on
\(S\). Write \(I,J\) for the two degree kernels and \(\Phi,\Psi\) for any
elements of degree one in their respective groups.

`PairInduction.ordinaryExpansion` uses `InductionDegree.coordinates` on the
\(I\)-fixed equivariant functions. The coordinates are their values at
\(\Phi^{-i}\) for \(0\le i<f\), each in the \(J\)-fixed space. Right translation
by \(\Phi\) shifts the coordinates, taking the last one to the first by the
action of \(\Psi\). The cyclic block determinant `eulerPolynomial_cyclicBlock`
therefore changes the source Euler polynomial by \(X\mapsto X^f\).

The norm factor in \((N_B b)(g)=\nu(g)N_A(b(g))\) is invertible, so
`kernelInduction` identifies the kernel representation with induction of the
kernel by considering each value of the function. Applying ordinary expansion
to that representation gives `kernelExpansion`. For the dual,
`dualInduction` upgrades the coset pairing `FiniteRepresentation.induceDualEquiv`
to an equivalence of pairs. On each coset representative \(g\), both ways of
moving monodromy through the pairing give
\(-\nu(g)\ell(g)(N_A(b(g)))\). This accounts for the negative transpose
in the dual pair.

## The signed quotient determinant

`wdCorrectionSubquotient` factors the Euler polynomial on the full fixed
space as the product of the kernel and quotient Euler polynomials. By the
preceding expansions and cancellation of the kernel polynomial, whose
constant term is one, `quotientExpansion` gives the same substitution on
the quotient. Cancellation takes place before evaluation, so zeros of the
Euler denominator pose no restriction.

For an invertible quotient operator \(T\), let \(P(X)=\det(1-XT)\).
The degree of \(P\) is the dimension and its leading coefficient is
\(\det(-T)\), by reversal of the characteristic polynomial and evaluation
at zero. Hence `correctionFormula` expresses the correction as
\(\operatorname{lc}(P)z^{\deg P}\). Substituting \(X^f\) preserves that
leading coefficient and multiplies the degree by \(f\). This yields
\(\det(-z\Phi) = \det(-z^f\Psi)\) on the corresponding quotients, including
the sign. `PairInduction.compare` combines the three identities.

## Specialization in the common closure

`fieldDegree` transports each field's own degree by `standaloneWeilEquiv`.
Its kernel is the specified inertia subgroup. The standard degree-one lift
has the prescribed norm, and `frobenius_coset` then gives degree one for
every supplied geometric lift. To prove `nested_degree`, compute the same
base degree of a nested element using each field. The tower formula
`extensionResidueDegree_comp` permits cancellation of the positive residue
degree of \(E/F\), leaving the multiplier \(f=f(L/E)\).

Finally `extensionSpectralParameter_pow` gives \((q_E^{-s})^f=q_L^{-s}\)
for the actual field inclusion. The proof applies `compare` to the subgroup
inside \(W_E\) and uses `WeilDeligne.Transport` along `nestedWeilEquiv` to
return to \(W_L\). The continuity hypothesis remains in the theorem. The
algebraic determinant argument uses no continuity or semisimplicity and
allows arbitrary monodromy.
