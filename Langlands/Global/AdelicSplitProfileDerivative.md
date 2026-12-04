# Split polynomial-exponential profiles under differentiation

The module `Langlands.Global.AdelicSplitProfileDerivative` introduces a finite-dimensional
space of polynomial-exponential profiles for the orbits of the split component of a
standard parabolic. It shows that this space is preserved by right derivatives and
translates, and it passes between profiles and decompositions into functions with
polynomial orbits.

Let \(G\) be a group over a number field \(F\) with a standard parabolic family, \(J\) a
standard index, \(P = P_J\), \(V\) the real dual of the character space of \(P\)
(`RealCharacterDual`), \(\mathfrak A_J\) the positive real points of the split
component (`positiveSplitComponent`), embedded in \(G(\mathbb A)\) by the parabolic,
and \(\log a\in V\) the character logarithm `characterLog` of \(a\in\mathfrak A_J\).
For a finite set \(S\) of real-linear maps \(V\to\mathbb C\) and \(n\in\mathbb N\), a
profile is a function \(v\mapsto\sum_{b\in S}p_b(v)e^{b(v)}\) with every \(p_b\) a
complex polynomial function of degree at most \(n\) (`polyExpCombination`).

## Definition

`HasSplitOrbitProfile J S n f`: for every \(g\in G(\mathbb A)\) there are polynomials
\(p_b\) (\(b\in S\)) of degree at most \(n\) with
\(f(ag)=\sum_{b\in S}p_b(\log a)\,e^{b(\log a)}\) for all \(a\in\mathfrak A_J\). The
polynomials may depend on \(g\).

## Statements

`PolyExpLimit.polyExpCombination_injective_on_finset`. For a finite set \(S\) of
real-linear maps \(V\to\mathbb C\) and any \(n\), the profile map
\((p_b)_{b\in S}\mapsto\sum_b p_b e^{b}\) is injective.

`HasSplitOrbitProfile.hasDerivAt`. If \(f_t\) has a profile for \((S,n)\) for every
\(t\in\mathbb R\) and \(t\mapsto f_t(g)\) has derivative \(f'(g)\) at \(t=0\) for every
\(g\), then \(f'\) has a profile for \((S,n)\).

`HasSplitOrbitProfile.exists_polynomialOrbit_decomposition`. If \(f\) has a profile
for \((S,n)\) and \(\lambda_b\) is a complex character parameter of \(P\) whose pairing
`complexParameterPairing` is \(b\) for each \(b\in S\), then
\(f=\sum_{b\in S}f_b\) with \(f_b\) satisfying `HasPolynomialOrbit` for \(\lambda_b\) and
degree \(n\): for each \(g\), \(f_b(ag)\,a^{-\lambda_b}\) is a polynomial of degree at
most \(n\) in \(\log a\).

`hasSplitOrbitProfile_of_decomposition`. If each \(f_j\) (\(j\) in a finite type) has a
polynomial orbit for \(\lambda_j\) and degree \(n\), then \(\sum_j f_j\) has a profile
for the image of \(j\mapsto\) `complexParameterPairing` \(\lambda_j\) and degree \(n\).

`HasSplitOrbitProfile.exists_decomposition_with_labels`. If \(f\) has a profile for
that image set and degree \(n\), then \(f=\sum_i f_i\) with each \(f_i\) having a
polynomial orbit for \(\lambda_i\) and degree \(n\). The index set is that of the
original labels. Among labels with the same pairing, one receives the summand of that
frequency and the others receive zero.

`HasSplitOrbitProfile.rightTranslate`. If \(f\) has a profile for \((S,n)\), so does
\(g\mapsto f(gs)\) for every \(s\in G(\mathbb A)\).

`hasSplitOrbitProfile_sum`. Finite linear combinations of functions with profiles for
\((S,n)\) have profiles for \((S,n)\).

`HasSplitOrbitProfile.adelicIteratedDirectionalValue`. Let \(G\) be smooth of relative
dimension \(d\) and \(f\) adelic smooth (`IsAdelicSmoothFunction`) with a profile for
\((S,n)\). For every word \(w\) of real directions, the iterated right directional
derivative `adelicIteratedDirectionalValue` of \(f\) along \(w\) has a profile for
\((S,n)\).

## Proof

Injectivity: choose a direction \(w\in V\) on which the elements of \(S\) take
distinct values (`exists_separating`). On each line \(x+tw\) a profile becomes a
one-variable sum of polynomials times distinct exponentials, and such a sum vanishes
identically only if every polynomial vanishes (`ev_eq_zero_of_forall`).

Derivatives: `standardPositiveLog` identifies \(\mathfrak A_J\) with \(V\). For fixed
\(g\) the functions \(x\mapsto f_t(e(x)g)\) lie in the finite-dimensional space
`polyExpSpace` of profiles. The difference quotients lie in it and converge pointwise to
\(x\mapsto f'(e(x)g)\). A finite-dimensional subspace is closed in the product
topology, so the limit lies in it.

Decomposition: the summand \(f_b(g)\) is the coefficient \(p_b(0)\) of the profile at
\(g\). Translating the profile at \(g\) by \(a\) gives a second profile at \(ag\), and
injectivity identifies the coefficients. This is the polynomial-orbit law. Grouping
summands by frequency gives `hasSplitOrbitProfile_of_decomposition`, and choosing one
representative label for each frequency gives `exists_decomposition_with_labels`.

Derivative words: by induction on the word. Each letter is the derivative at \(t=0\)
of right translation by a smooth curve through the identity
(`exists_ambientDirectionalCurve`). Right translates keep the profile, so
`HasSplitOrbitProfile.hasDerivAt` applies.

## Provenance

The polynomial-exponential behaviour of constant terms along the split component is
the exponent theory of automorphic forms, [E. Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §2,
p. 311](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=320), after
Arthur. The profile space and its stability under derivatives are the form in which
the Library uses it.
