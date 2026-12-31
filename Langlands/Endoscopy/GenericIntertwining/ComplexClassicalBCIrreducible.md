# Irreducibility of the unitary principal series of complex Sp and odd SO

`bcPrincipalSeriesIrreducible` proves `BCPrincipalSeriesIrreducibleStatement b n` for both $\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$. This is the corresponding case of Wallach, *Cyclic vectors and irreducibility for principal series representations* (1971), Theorem 4.1, p. 112. The proof uses a compact highest-weight argument.

Let $d$ be any tuple with unitary characters. By definition `bcPrincipalSeries b d` is normalized induction from the continuous character `bcInducing b (dataCharacter d)` with split exponent `bcExponent b d`. The real part of this exponent vanishes by `bcExponent_re`. The complex group is connected by `bc_connectedSpace`, and multiplication by $i$ on the real matrix Lie algebra supplies `bcComplexStructure`. The diagonal Levi is commutative, so `bcBorel_minimal` and `bcBorel_zeroLevi_abelian` supply minimality and the abelian zero Levi Lie algebra.

These are exactly the hypotheses of `ParabolicPair.isIrreducible_complexPrincipalSeries` in `CompactInducingParameter`. In that criterion, the differential of the inducing character controls evaluation on the compact Cartan. The imaginary split exponent gives the bound on the component of the infinitesimal parameter along opposite compact directions. The diagonal highest-weight test uses these restrictions to rule out a nonzero proper closed invariant subspace.

All hypotheses hold for $n=0$ as well. The argument needs no choice of a regular inducing character or Weyl chamber, so equal, inverse and trivial characters are included. It uses neither a local intertwining relation nor packet classification.
