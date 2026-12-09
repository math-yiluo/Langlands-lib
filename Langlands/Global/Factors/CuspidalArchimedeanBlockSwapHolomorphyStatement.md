# Archimedean normalized block swaps for cuspidal place models

`Langlands.Global.CuspidalPairEisenstein.CuspidalArchimedeanBlockSwapHolomorphyStatement`
is the cuspidal specialization of `UnitaryHolomorphyStatement` to the transposition of the two
blocks of sizes \(r+1\) and \(t+1\).

Let \(F\) be a number field with compact `AdeleQuotient F`, and let \(T,T'\) be cuspidal operator
realizations of these ranks with unitary central characters. At a real place, take standard
parameters of the two realizations in the sense of `HasRealPlaceParameter`, and let \(\pi\)
be the ordered pair of their real standard blocks. At a complex place use
`HasComplexPlaceParameter` and the complex standard blocks.

Assume `UnitaryHolomorphyStatement`. In either case there is \(\varepsilon>0\) such that,
for every scaling \(a\in F_v^\times\) of the standard additive character and every
\((s_0,s_1)\in\mathbf C^2\) with \(\operatorname{Re}(s_0-s_1)>-\varepsilon\), the normalized
intertwiner for the transposition is holomorphic at \((s_0,s_1)\), and every value of it there
is nonzero. These conclusions use `IsNormalizedHolomorphicAt` and `IsNormalizedValue` with
the corresponding real or complex parameter system. The choice of \(\varepsilon\) can depend
on the place and the two standard models. It is made before \(a\) and \((s_0,s_1)\).

## Source

Mœglin and Waldspurger's Proposition I.10 gives holomorphy and nonvanishing for unitary
blocks on the domain determined by the exponents in their inducing presentations. Section
I.11 identifies the singleton segments in the Whittaker case. For the two-block
transposition the ordering condition in Proposition I.10 becomes the single inequality on
\(\operatorname{Re}(s_0-s_1)\) above.
[C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.10, pp. 639–640, and §I.11, p. 640](https://www.numdam.org/articles/10.24033/asens.1595/).
