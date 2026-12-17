# The common local Haar factor in central descent

Waldspurger §4.4, p. 144, fixes the stabilizer measure for the simply
connected cover by conjugation, passage to the Lie algebra and removal of
the central summand. The comparison of quotient measures on p. 146 refers
to §3.10 of *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*.
There the exponential identifies volumes on sufficiently small open
neighborhoods of zero.

`NormalizedProductStatement` uses the hypotheses of
`CongruenceProductStatement`, with $Z,H$ nonarchimedean in the sense of
having bases of open subgroups at the identity. Write the product
homomorphism as $f(b,c)=i(b)j(c)$. Take $a\in G$, subgroups $T\subset G$
and $S\subset H$ satisfying
$$c\in S\iff a j(c)a^{-1}\in T,\qquad a i(Z)a^{-1}\subset T.$$
The measures $dt,ds$ on $T,S$ are Borel Haar measures.

`MeasuredExponential` is an open partial homeomorphism sending zero to one
and matching the given measures on all open neighborhoods of zero in its
source. In Lie coordinates given by topological abelian groups $X,Y$, take
such charts for $Z,S,T$, with Lie measures $dx,dy,dx\times dy$ respectively.
Here $dx,dy$ are Borel additive Haar measures with $dy$ σ-finite. On the
overlap of their domains require
$$\exp_T(b,c)=a f(\exp_Z(b),\exp_S(c))a^{-1}.$$
The chart for $T$ thus uses the conjugated product coordinates. The
existence and compatibility of the exponential charts and the geometric
hypotheses on the integral model are inputs.

The conclusion is `Nonempty (LocalProduct j T S a dg dh dt ds)`, the
neighborhood and measure data used by `QuotientChartStatement`. In
particular the stabilizer and ambient volume identities hold with a single
positive finite factor. No comparison of the group volumes on a specified
pair of compact open subgroups is required in the hypotheses.

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  §§2.4 and 4.4, pp. 124 and 144–146.
* J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
  orbitales*, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`,
  §3.10, pp. 39–40.
