# Relative Eisenstein continuation on a dense imaginary domain

`RelativeEisensteinGenericImaginaryContinuationStatement` takes a smooth affine group scheme
\(G\) locally of finite type over a number field \(F\), with a standard parabolic family and nested
members \(P_L \subseteq P_J\). The data include a nested Levi pullback presentation of \(P_L\)
as the inverse image of a parabolic under \(P_J \to M_J\). A maximal compact subgroup
\(K \subseteq G(\mathbb A)\) has the Iwasawa property for \(P_L\) and for the minimal standard
parabolic, and its pullback to every standard Levi is maximal compact. Automorphy uses the
archimedean part of \(K\) and a given closed matrix embedding of \(G\). The inducing form
\(\psi\) is automorphic on \(U_L(\mathbb A) M_L(F) \backslash G(\mathbb A)\) for these data.

The statement gives a relative family in the full complex character space of \(P_L\),
meromorphic at each adelic argument and holomorphic on a common domain. In every real linear
chart the pullback of that domain under \(x \mapsto ix\) is open and dense. In a sufficiently
regular region for \(P_L \cap M_J\) in \(M_J\), the defining relative series of the twist of
\(\psi\) by the \(P_L\) Iwasawa height is absolutely summable and gives the value of the family.
The values on the holomorphy domain are automorphic on
\(U_J(\mathbb A) M_J(F) \backslash G(\mathbb A)\) for the same compact and matrix data.

The theorem `relativeEisensteinGenericImaginaryContinuation` applies
`normalizedLeviSliceBasis` to express all normalized compact translates of \(\psi\) on
\(M_J(\mathbb A)\) in a finite span. The basis slices are automorphic for the intrinsic
parabolic by `normalizedNestedLeviAutomorphy`. The complex restriction to the intrinsic
parabolic is an equivalence. Its real counterpart is injective by compatibility with
imaginary parameters and has a right inverse induced by the inner-parabolic projection.

Apply `eisensteinGenericImaginaryContinuation` to each basis slice. The finite intersection
of the pullback domains is open and dense in complex coordinates, and its imaginary trace
is open and dense because each real coordinate chart transports to one for the intrinsic
parameters. For an adelic argument with Iwasawa decomposition \(g = u m \kappa\), evaluate
the finite combination of the continued slices at \(m\) and multiply by the outer half
modulus at \(m\). This is meromorphic on the common domain. In a common regular region,
`eisensteinAbsoluteConvergence` and `eisensteinSeries_sum_mul` identify the combination with
the absolutely convergent ordinary Eisenstein series of the slice at \(\kappa\).
`relativeEisensteinLeviComparison` then gives the ambient relative series and its summability.
Conjugating \(u\) by a rational point of the outer parabolic leaves it in \(U_J(\mathbb A)\),
which acts trivially on the twisted inducing function. Finally,
`relativeEisensteinHolomorphyAutomorphyReduction` and `parabolicSliceAutomorphyCriterion`
give automorphy at every point of the holomorphy domain.

## Mathematical origin

Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023), (3.5) on p. 14 and
(4.1) on p. 16, describes the normalization of the Levi slice and the relative Eisenstein
series. The domain assertion follows from applying the ordinary continuation of
Bernstein and Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math.
Soc. 37 (2024), Theorem 2.3, p. 191, with the generic imaginary-domain result for ordinary
series. The construction provides the relative summands in Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), (12),
p. 322, on a domain suitable for generic imaginary specialization.
[Ordinary generic continuation](AdelicEisensteinGenericImaginaryContinuation.md)
