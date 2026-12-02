# The classical site functor on the small étale site over ℂ

Let \(X\) be a scheme locally of finite type over \(\mathbf C\).
`complexPoints X` has the Library's topology on relative complex
points. The functor `classicalSiteMap X` sends an étale object
\(Y\to X\) to \(Y(\mathbf C)\to X(\mathbf C)\), viewed as a local
homeomorphism. The local homeomorphism property is the complex case
of `henselianEtalePointLocalHomeomorph`.

The functor preserves finite limits. The forgetful functor from the
small étale site preserves finite limits. The finite limit property
of the topologized point functor then gives preservation in the
ordinary slice over \(X(\mathbf C)\). The full inclusion of relative
local homeomorphisms reflects these limits.

`classicalSiteMap_coverPreserving` uses `Scheme.pointSmallEtale` at
the composite of a complex point of an étale object with its
structure map to \(X\). The geometric point lifts through an arrow
of every covering sieve, and the lift is a complex point on the
domain. Hence the image sieve jointly covers the complex points.
Finite limit preservation gives representable flatness, and
cover preservation then gives continuity in the sense that
restriction takes sheaves to sheaves.

The construction is the complex-point form of the functor on sites
in J. S. Milne, *Étale Cohomology* (1980), III §3, discussion
following Lemma 3.14 on printed p. 118 (one-based PDF p. 132,
registered source `milne-1980-etale-cohomology`).
