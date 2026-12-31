# Two coroot directions for the compact highest weight test

`DiagonalCartan.isIrreducible` combines the compact highest weight estimate
in `DiagonalUnitaryEstimate` with the criterion in `VoganPrincipalTest`.
The Cartans must split, the compact Cartan must be stable under compact
conjugation, and the ambient infinitesimal parameter $\Lambda$ must have
zero real part on the anti-diagonal of the imaginary compact Cartan. The
other inputs are connectedness of the group, a nonzero unitary Hilbert
representation with that infinitesimal character, and character evaluation
for a minimal pair with the indicated infinitesimal covariance. The weight
of evaluation is the diagonal restriction $\delta$ of $\Lambda$.

Write $D(\mu)$ for `corootDirection` and $q(\mu)$ for `corootNormSq`.
The test `corootTest` compares first at $Z=D(\delta)$. To resolve ties it
uses a regular $Y=D(\eta)$ supplied by `exists_regular_corootDirection`.
For a normalized root $\alpha$ with coroot $h_\alpha$,

$$
\operatorname{Re}\alpha(D(\eta)) =
\operatorname{Re}\eta(h_\alpha)\, q(\alpha)/2,
\qquad q(\alpha)>0.
$$

The real functionals $\nu\mapsto\operatorname{Re}\nu(h_\alpha)$ are
nonzero, as seen by taking $\nu=\alpha$. Avoid their finitely many kernels
simultaneously, then take $\eta=\delta+t\nu$ for sufficiently small positive
$t$. The perturbation lemma of `VoganCompactRegular` ensures all these
coordinates are nonzero and the positive ones stay positive. Thus negativity
of a root at $Y$ implies nonpositivity at $Z$. Both directions are negated by
compact conjugation, by `compactConj_corootDirection`.

Every nonzero unitarily embedded subrepresentation supplies a highest vector
for $Y$ of weight $\mu$ with $q(\mu)\le q(\delta)$. If the comparison at $Z$
gives $\operatorname{Re}\mu(Z)\ge\operatorname{Re}\delta(Z)$, then

$$
q(\mu-\delta) = q(\mu)-q(\delta)-2\operatorname{Re}(\mu-\delta)(Z)\le 0.
$$

Each square in this sum vanishes, so the real parts of the weights agree
on every coroot, hence at $Y$. This proves the comparison required by
`PrincipalSeriesHighestTest.Accepts`. Equality on the center is unnecessary.
The argument also works for an empty root set. The highest weight test
now gives irreducibility.
