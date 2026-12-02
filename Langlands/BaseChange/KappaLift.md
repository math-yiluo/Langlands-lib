# The character identity for cyclic automorphic induction

Let \(E/F\) be a cyclic extension of nonarchimedean local fields of degree \(d\).
Use the restriction of scalars embedding of \(H=\mathrm{GL}_m(E)\) in
\(G=\mathrm{GL}_{md}(F)\) defined by the basis `b`. The generator `σ₀` and the
element `e₀` determine the transfer factor in `CyclicInductionTransfer`.

`IsKappaIntertwiner κ π A` requires that the linear endomorphism \(A\) of the
space of \(\pi\) be nonzero and satisfy
\[
  \pi(g)A=\kappa(\det g) A\pi(g)
  \qquad(g\in G).
\]
Thus \(A\) intertwines \((\kappa\circ\det)\otimes\pi\) with \(\pi\).
For irreducible \(\pi\), the kernel and image are invariant subspaces of
the twist and \(\pi\), respectively. The twist is irreducible since its
operators differ from those of \(\pi\) by nonzero scalars. Hence \(A\)
is an isomorphism.

The direction agrees with the character covariance in Henniart–Herb,
§3.9, and the convention of Henniart–Lemaire, §4.2. The displayed
intertwining relation in Henniart–Herb, §3.7, has the inverse convention.
To see which relation goes with the orbital integral, put
\(\phi^x(g)=\phi(xgx^{-1})\). Conjugation preserves Haar measure, so
\(\pi(\phi^x)=\pi(x)^{-1}\pi(\phi)\pi(x)\). Cyclicity of the trace of the
finite-rank integrated operator and the relation
\(\pi(x)A\pi(x)^{-1}=\kappa(\det x)A\) give
\(\operatorname{tr}(\pi(\phi^x)A)=\kappa(\det x)
\operatorname{tr}(\pi(\phi)A)\).
On the regular set this yields
\(\Theta_\pi^A(x^{-1}\gamma x)=\kappa(\det x)\Theta_\pi^A(\gamma)\).
It pairs with the inverse covariance of the \(\kappa\)-orbital integral
in Henniart–Herb, §3.6, Remark 2.

`IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` assumes admissibility through
`hτ` and `hπ`. It requires \(c\ne 0\), the intertwining relation above,
and
\[
  \operatorname{tr}(\pi(\phi)A)=c\,\operatorname{tr}(\tau(f))
\]
for every pair of Haar measures on \(G,H\) and for each pair of
Schwartz–Bruhat functions \(\phi,f\) with matching orbital integrals
(`AreKappaMatching`). The support of \(\phi\) is contained in the regular
semisimple set of \(G\). Each point in the support of \(f\) has regular
semisimple image in \(G\). These are the support conditions of
Henniart–Herb, §3.7. The traces are the Library's `twistedDistribution`
and `Character.distribution`.

Henniart–Herb fix the Haar measures on \(G,H\) using their maximal compact
subgroups in §3.5. To pass to measures that are \(a\) and \(b\) times
those fixed measures, respectively, multiply the tests \(\phi\) and
\(f\) by \(a\) and \(b\) and use the fixed measures. The quotient orbital
integrals are the same in these two descriptions when the common
centralizer measure is kept fixed. The integrated operators are also
the same, so the same \(c\) works for the new measures. Independence of
the common centralizer measure follows from the equal inverse rescaling
on both sides of the matching equation (§3.6, Remark 1).

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  Sections 3.5–3.7, printed pp. 140–142, give the normalization, matching,
  and lift by distributions. Section 3.9, printed p. 143, gives the
  covariance used by §3.11, printed pp. 144–145.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- G. Henniart and B. Lemaire, *Intégrales orbitales tordues sur GL(n, F)
  et corps locaux proches : applications*, Canad. J. Math. 58 (2006),
  1229–1267. `henniart-lemaire-2006-integrales-orbitales-tordues-corps-proches`,
  SHA-256 `c420f6c8e430f5cb2fbac12847cb2e6a6ab6e4c48a7e7015e694aef12a7a3e95`.
  Section 4.2, printed p. 1252, uses \(A\) from the twist to \(\pi\) in
  the trace and gives the corresponding covariance.
  [DOI](https://doi.org/10.4153/CJM-2006-044-5)
