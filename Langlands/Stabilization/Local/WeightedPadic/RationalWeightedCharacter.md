# Weighted characters of the rational twisted group

This file states the construction of \(J_{\tilde M}^{\tilde G}\) for
tempered finite-length \(\omega\)-representations in a fixed rational
chamber system. The definition follows Waldspurger, *La formule des traces
locale tordue*, arXiv:1205.1100v2, §§2.5–2.7, pp. 36–39, with the height
coefficients of §6.4, pp. 133–135. The acting groups are rational points
over a nonarchimedean local field of characteristic zero. The ambient
character is unitary and trivial on the fixed center.

## Weight on the smooth space

Write \(P\) for the base parabolic of `C : RationalChambers L e R a`.
`C.Space τ` is the space of normalized sections induced from the
underlying representation of \(\tau\) at zero twist. `C.IsWeight τ W`
requires the endomorphism \(W_s\) of this space to act on **every**
`IsWeightBlock` by the continued operator at \(s\). Thus the individual
chamber operators use standard weak integrals in both directions, and
the product with the opposite operator uses the half shift.

`RationalWeightedCharacterStatement` asserts existence and uniqueness of
this weight, including the norm limit of the chamber sum at auxiliary
zero on the regular set of each block. The construction uses
`BlockRegularityStatement`. Every finite-dimensional subspace lies in
the fixed space of some open subgroup of the common compact open, by
smoothness applied to a finite basis. The block operators agree on
intersections, so determine a linear endomorphism at each parameter.
The limit is the one in `WeightedCharacterStatement`, with the same
`RegularWeight.RegularData` on each block. A common dense set for a
countable cofinal choice of levels is obtained by Baire from the open
dense sets of those levels. One can include any prescribed block in this
countable family.

## Integrated action and trace

`IsWeightedFamily` identifies the induced action by `SameRestriction`
and `Induces` at \(P\). With \(\rho_s\) the ordinary induced action and
\(A_s\) the action at the twisted origin, `WeightLaws` gives
\[
 J(\tau,s,f)=\operatorname{tr}\left(
 W_s\left(\int_{G(F)} f(g)\rho_s(g)\,dg\right) A_s\right).
\]
Here \(dg\) is `X.D.dg`. The integral is the finite-rank Hecke action,
and the product in `InducedAction.weightedCharacter` gives the same
trace by cyclicity. When both twists are identity automorphisms, the
Levi origin maps to the identity, the character is trivial and the
inducing operator is the identity, the assertion includes \(A_s=1\)
and the ordinary weighted trace. Indeed the origin then acts trivially
on the radical, with modulus one, in the formula of §2.5 (3).

There is a unique family with this description for the chosen system.
`weightedFamily` selects it given the uniqueness assertion. The scope of
uniqueness fixes the chamber system, including its base and metric.

## Fourier coefficients

`CharacterLaws` asserts continuity and smoothness on the imaginary
torus of every test evaluation. The compact polynomial property of
`TwistedInductionStatement` and the covering by fixed spaces give the
finite compression of `IntegratedPolynomialStatement`. On this space
the weight has a Laurent denominator without unitary zeros, yielding
the asserted smoothness. For probability Haar measure \(\sigma\),
\[
 c(x)=\int \operatorname{phase}(-x,s)\,J(\tau,s,f)\,d\sigma(s)
     =\texttt{rationalCoefficient}(e,\sigma,J,\tau,e^{-1}x,f).
\]
Integrability, rapid decrease, summability of the positive-phase
expansion and equality of its sum with the trace at every parameter
are conclusions.

The intertwining data are invariant under ambient twists. The ordinary
induced representation and origin operator transform by the two
characters of `TwistedInductionStatement`, giving `CentralEquivariant`
in the ambient chart based at the image of the Levi origin. The base
chart of \(C\) and the original chart \(L\) have the same embeddings.
Using `HeightSupportStatement` and returning to the original heights,
for all multipliers \(b\) the coefficient at \(y\) of the test
\((b\circ H_{\tilde G})f\) is the coefficient at \(y\) of \(f\) times
\(b(\texttt{Weighted.leviHeight}\ L.L\ y)\). This uses the affine
projection, including the translation by the image of the origin.
