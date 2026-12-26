# Finite components of the induction in X.7.1

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, printed p. 1225, fixes a global twisted Levi
\(\tilde M\subset\tilde G\) and a set of places containing the ramified
places. Here `V` lists the finite places only. Infinite places are
indexed separately.

`ProperLeviMap` fixes the rational inclusion, the image of the twisted
origin and the restriction of the adelic character. `Component` compares
the local group over the actual completion with the base change of the
global group, intertwining the two twists. Its single-place inclusion has
the given component at that place and identity at every other place. The
local character is the pullback of the adelic character. `AtLevi` imposes
the scalar extension equations for the inclusion and the origin. These
are compatibility requirements on the local charts.

## Hypotheses

`Hypotheses` has the following content for a specified full expansion.

* At each finite \(v\in V\), for all geometric inputs and all tests,
  \(I_{\tilde L}^{\tilde G}(\gamma,\omega,f_v)
    =I_{\tilde L}^{\tilde G,\mathcal E}(\gamma,f_v)\)
  for every \(\tilde L\) strictly above \(\tilde M\). The same equality
  holds for every pair \(\tilde L\subseteq\tilde L'\) with \(\tilde L'\)
  proper in \(\tilde G\), with ambient space \(\tilde L'\). These are
  `Fixed` and `Proper` with `ComparisonAssertion`. The domain `P` must
  select the relevant weighted systems. The Haar lines and the restriction
  of the character are those of `PadicInduction`.
* For every proper Levi in the expansion and every allowed pair
  \((\nu,c^V)\), `projected` equals `family.atPair`. This is the
  coefficient form of the global spectral induction hypothesis X.5.10
  used on p. 1225, with discrete traces tested at \(f_V1_{\tilde K^V}\).
  It uses the spherical level, infinitesimal character and outside
  quasi-automorphic labels of `Spectral.AdelicProperLevi`.

## Consequences

The two finite-place hypotheses restrict to the regular ones of X.3.5,
p. 1164. `FiniteRows` identifies each proper interval used by the spectral
comparison at a finite place with actual ordinary and endoscopic weighted
rows. Both forms use the same test coordinates and the same common
strongly regular orbit. The intervals have no finite indices off `V`.
`InfiniteRows` states the additional regular comparison on the infinite
intervals used by the spectral argument. It is an input from the
archimedean geometric induction of X.7.1 and the real weighted comparison
of Chapter V. This statement does not construct the infinite components.

The resulting `Intervals.GeometricInduction` is the premise used for
weighted character transfer in X.4.9, pp. 1200–1202. Given its implication
to `T.LocalComparison`, the spectral stabilization results
`AdelicProperComparisonStatement` (X.5.10–X.5.11, pp. 1217–1219) and
`TripletDescentStatement` (VI.6.5, pp. 709–710) give summability at each
proper Levi and
\[
 T_{\mathrm{inv}}=\sum_{j\in E(V)}i(\tilde G,G'_j)\,T_j .
\]
The coefficients are `B.weight` in the global MW normalization. The
inverse relative Weyl orders are already included in `T.invariant`.
This equality concerns the proper part of the spectral expansion.
