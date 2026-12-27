# Archimedean lifting from trace models

`SimpleTraceStatement` gives a criterion for the joint infinite model
in `SimpleGlobalStatement`. The desired projection is motivated by
Arthur, *The Endoscopic Classification of Representations*, §2.1,
Proposition 2.1.1 and Corollary 2.1.2, pp. 61–62, and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv v5, §3.1, Proposition 3.1.1(b), (3.1.9), p. 44.
The analytic setting is that of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, IV.1.3–4, pp. 429–433, and
IV.3.3–5, pp. 460–464. The result is a derived implication for the
trace models of `Langlands.Endoscopy.Archimedean.FiniteTypeTransfer`.

Tag every elliptic basis element in the source model by its Levi.
`combined` uses each chart's given size and parameter dimension and
takes the maximum dimension bound over Levi subgroups. `flatten`
reads all Levi transforms in these coordinates. The group action in
the source model must read each scalar coordinate at an equivalent
parameter, as specified by `WeylRows`.

The stable target model comes with an injective transform on its
quotient. `StableRows` requires a parametrization of all its coordinates
by charts \(j\) with the parameters of the corresponding source charts
\(\iota(j)\). Each chart has a single spectral type and there are
finitely many charts over any one type. As a function of the test and
the entire twist variable, each row lies in the finite linear span of
ordinary target trace rows pulled back by affine complex isometries
preserving the real-part norm. Each change has its own size and
translation bound. The coefficients in this span are independent of
the test and the twist.

`TraceComparison` compares the test spaces of the orbital pair with
those of the two trace models. The source map covers the tests bounded
by finitely many compact types, and each target test has such a bound.
The normalized spectral transfer is restriction along \(\iota\) with
coefficient one. This identity, invariance of the target values,
saturation and reflection of parameter equivalence in `Charts`, and
a common evaluation on regular orbital rows are hypotheses. In
particular the criterion requires these identifications for the
specific datum and embedding.

Under these conditions the simple spectral model exists, including
realization on the source, separation on the stable quotient, finite
chart support and the full exponential-type estimate of IV.1.3 (1).
Applying `SimpleInfinityStatement` gives a matching source on every
regular row for each target test. All archimedean variables may be
kept together in this argument.
