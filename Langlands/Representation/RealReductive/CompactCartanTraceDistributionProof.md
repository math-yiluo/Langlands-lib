# The compact character distribution on the regular Cartan slice

The argument uses `compactKTypeWeylNumerator`, the finite compact Weyl character formula for irreducible differentiable representations of the maximal compact subgroup. It supplies finitely supported numerator coefficients with the dominant values, lattice support and signed reflection rule used below. For a connected real reductive group with compact Cartan, let $\theta(X)$ denote the value of the given regular character at $\exp X$. Write $C$ for the compact positive roots and
$$
D(X)=\prod_{\alpha\in C}(1-e^{-\alpha(X)}).
$$
For each continuous compactly supported test $f$ whose support exponentiates into the regular locus, the comparison is
$$
\sum_\nu m(\nu)\int f(X)e^{\nu(X)}\,dX
=\int f(X)\theta(X)D(X)\,dX,
$$
assuming the summability on the left and the lattice, multiplicity and signed Weyl transformation conditions on $m$ in `CompactCartanTraceDistributionStatement`.

## Sources and conventions

A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton Mathematical Series 36 (1986), pp. 437–439, (12.20), Lemma 12.8 and (12.24), compares the compact trace distribution with the regular character of the group. N. R. Wallach, *Real Reductive Groups I*, Pure and Applied Mathematics 132 (1988), §8.2.2, p. 295, gives a comparison using orbital integrals. See also §8.7.2, pp. 323–325, (4)–(7), for the compact Weyl character calculation in the discrete series application. The argument here derives a tested identity directly on the exponential slice. It uses neither the discrete series multiplicity formula nor classification. The single product $D$ gives exponents $w(\nu+\rho_C)-\rho_C$ in a finite numerator. There is no Weyl integration factor in this identity. The measure defining the character also normalizes the smoothing kernels, and the same additive Haar measure occurs on both sides of the comparison.

## Proof

1. `exists_compactTraceBlocks` decomposes the compact restriction into a total orthogonal family of irreducible finite-dimensional blocks. By `compactTraceBlockDifferentials`, the blocks admit compact Lie algebra actions, and the dimensions of their highest spaces sum to the corresponding dimension in the Harish-Chandra module. The proof uses admissibility and equivariant orthogonal projections. It compares copies of a type using irreducibility of their differentials and uniqueness of irreducible highest weight representations.
2. Apply the finite formula to each block. Write $\chi_i(X)$ for the trace of $\exp X$ on block $i$, and $c_i(\nu)$ for the coefficient of $e^{\nu(X)}$ in $\chi_i(X)D(X)$. At dominant integral weights the coefficients are highest space dimensions. The dimension identity therefore gives both $\sum_i c_i(\nu)=m(\nu)$ and $\sum_i |c_i(\nu)|=|m(\nu)|$ there. `hasSum_compactTraceCoefficients` extends both identities to all weights by shifted simple reflections.
3. `compactCartanBlockTrace` smooths the supplied character distribution with nonnegative, compact-conjugation-invariant tests of mass one. The diagonal block compressions are scalars $b_{ni}$ with $|b_{ni}|\le1$ and $b_{ni}\to1$ for each block. Trace class gives $\sum_i |b_{ni}|\dim B_i<\infty$. The translated test identity and regularity give uniform convergence of $\sum_i b_{ni}\chi_i$ to $\theta$ on the support of $f$.
4. The compact denominator and exponentials are continuous. `hasSum_of_compactTraceBlocks` integrates the finite numerators and uses the absolute-value identity from step 2 to sum over pairs of blocks and weights. The integrals of the smoothed sums against $fD$ converge to the left side by dominated convergence of series and to the right side by the uniform estimates in step 3. This establishes the identity for the stated continuous tests without assuming pointwise convergence of the unsmoothed block expansion.
