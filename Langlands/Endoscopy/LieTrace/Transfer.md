# Transfer with normalized Lie orbital integrals

The [kernel comparison](../LieKernel/Comparison.md) uses the quotient integral multiplied by the square root of the absolute Lie discriminant. These definitions give the ordinary and nonstandard transfer relations in the same normalization. `Converges P` records absolute convergence for every regular orbit and every Schwartz–Bruhat test with the quotient measures of `P`. It is separate from the identities of complex numbers.

## Ordinary transfer

`OrdinaryTransfer K D P Q` requires a single target test $h$ for each source test $f$. At each $y$ in `D.rows`, `OrdinaryMatches K D P Q f h` requires finite transversals and checks
\[
  \sum_{x:\ D.\mathrm{image}(y,x)} \Delta(y,x) J^G(x,f)
  = \sum_{y'\sim_{\mathrm{st}}y} J^H(y',h)
\]
for every pair of transversals modulo rational conjugacy. In particular an empty fibre imposes vanishing of the target sum. The factor omits the fourth term since the two normalized integrals carry their own discriminant factors. The intended data are those of Waldspurger (1997), §§1.1–1.3, with $K$ an algebraic closure and all ambient-regular rows, including the nonelliptic ones. The two groups of `OrdinaryData` need not be split over the ground field. Identifying the row set, relation and factor for an endoscopic datum and verifying regularity and compatibility are separate requirements.

## Nonstandard transfer

`NormalizedTransfer T P Q` requires both existential directions of `NormalizedMatches T P Q f h`, for the same Levi triple and the same two kernels. On each regular toral parameter whose corresponding classes both have rational points it requires finite transversals and equality of the stable sums of `J` for every pair of them. There is no ordinary transfer factor here. This is a derived normalization of [nonstandard transfer](../Nonstandard/TripleTransfer.md). Conversion to the unnormalized sums of Waldspurger (2006), §1.7, needs equality and nonvanishing of the corresponding discriminant factors, as well as the measure compatibility of §3.10. The two directions use the same relation on pairs of tests.

## Sources

- J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §§1.1–1.3, pp. 153–155 and §§2.2–2.5, pp. 159–162.
- J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript of 15 May 2006, §§1.5–1.7, pp. 12–15 and §3.10, p. 39.
