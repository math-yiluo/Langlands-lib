# Flat transport for smooth parabolic induction

For a parabolic pair \(P\) of a real reductive group \(G\), write \(K\)
for the chosen maximal compact subgroup and \(H_P\) for `P.iwasawaHeight`.
Let \(\sigma\) be a Hilbert representation of the zero Levi subgroup.
In the notation of `ArchimedeanModels`, `flatTransport σ ν ν'` is the
complex linear equivalence on smooth sections given by
\[
 I_P(\sigma,\nu)\longrightarrow I_P(\sigma,\nu'),\qquad
 F(g)\longmapsto e^{(\nu-\nu')(H_P(g))} F(g).
\]
Here and below the spaces are `P.normalizedInductionSmooth`. The
construction uses the smoothness along one-parameter subgroups specified
there. It gives no assertion of continuity in a topology on the spaces
of sections.

## Smoothness of the multiplier

The following argument derives the smoothness needed for a general
parabolic pair from the smooth comparison for Harish-Chandra vectors.
For a complex-valued real linear form \(\mu\) on the split part take the
trivial representation on \(\mathbb C\) and exponent \(\eta=-\mu-\rho_P\).
In the compact picture the constant function \(1\) is covariant and
gives a \(K\)-fixed Hilbert vector. By `normalizedInductionAdmissible`
for the one-dimensional inducing space, its \(K\)-finiteness puts it
in the Harish-Chandra space. The smooth section supplied by
`normalizedInductionSmoothComparison` has compact restriction \(1\) in
\(L^2(K)\), hence everywhere by injectivity on continuous functions.
For \(g=ks\), with \(s\) in the inducing subgroup, covariance now gives
\[
 F(ks)=e^{-(\eta+\rho_P)(H_P(ks))}=e^{\mu(H_P(g))}.
\]
This proves `smooth_height_exp`. Only this auxiliary scalar induction
uses admissibility.

## Characterization by compact restriction

The product rule `IsSmoothAlong.smul` and the additivity of height
under right multiplication by \(s\) give smoothness and the covariance
at \(\nu'\). Height vanishes on \(K\), so the transport fixes the
compact restriction. The factorization \(g=ks\) and covariance at a
fixed exponent imply `ext_compact`. This proves the inverse, identity
and composition laws by restriction. It also proves equivariance under
left translation by \(K\), and compatibility with `WeylLift.left` for
a lift carrying the parabolic with representative in \(K\), since then
right translation by that representative preserves \(K\).

For every path \(p:\mathbb C\to\mathfrak a_{P,\mathbb C}^*\),
`hasFlatLifts σ p` supplies the lifts of `ArchimedeanLine` by transporting
from \(p(0)\). Conversely `Flat.eq_flatTransport` recovers a flat
section at any parameter from its value at any other parameter. No
minimality of \(P\) or regularity of \(p\) is needed.
