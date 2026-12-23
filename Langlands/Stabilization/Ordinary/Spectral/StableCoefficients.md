# Stable coefficients of a discrete slice

In Arthur, *A stable trace formula I*, §7, pp. 97–102, the quasisplit
subtraction in (7.11) precedes stability. Its spectral expansion in Lemma 7.3(b)
uses the larger family. In *A stable trace formula III*, §9, pp. 129 and 132,
(9.2) removes the coefficients off the stable subset. Here the comparison is
performed separately at each infinitesimal character.

`StableFamily` specifies character coordinates at a quasisplit site and a
subset of indices. `coeff` evaluates the recursively defined residual slice on
an isolating test. By `coeff_eq` this is the ordinary trace minus the proper
sum on that test. `Factors` requires that the common character kernel lie in
the kernel of this subtraction. Under this hypothesis the evaluation is
independent of the lift and gives `expansion`. `stable_expansion` restricts
the series to the distinguished subset under the support assertion.

`OrbitalLevels.unstable` is the sum of the extensions by outside units of the
unstable subspaces of the given geometric models. `Separates` requires
vanishing on this sum for the stable indices and independence on it for the
complement. In `supported_iff` the forward direction evaluates the stable
series. Conversely the subtraction kills the sum by linearity, so a lift
inside the sum isolates each coefficient outside the stable subset.
`supported_of_comparison` applies (9.2) at each of these levels and uses the
radius compatibility to cover all labels. Neither coverage of all adelic
unstable tests by this family nor separation for any particular character
family is asserted.

`delta` evaluates an endoscopic character on an ordinary single test. Under
the indicated kernel inclusion, `delta_expansion` gives the forward change of
coordinates as in [I] §5, pp. 77–79, (5.6). `principal` evaluates the full
residual expansion there, producing the difference between `aDisc` extended by
zero and the proper part of (7.11). The factors are multiplied without complex
conjugation. Identification with the adelic transfer factors and the spectral
families of [I] is additional mathematical content. The recursive distribution
uses only lower rank subtractions. No current rank support conclusion is used
to define its coefficients.
