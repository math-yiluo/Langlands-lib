# Transport at one end of the inner-form relative factor

These lemmas in `Langlands.Endoscopy.TransferFactor.Weil.Inner` compare
the terms in Langlands and Shelstad (1987), §§3.4 and 3.7, under a change
of choices. They retain the cocycle determined by a specified conjugator.

* `mem_torusPoints_of_commute` uses density of geometric points of the
  smooth torus, then the equality of the centralizer of a maximal torus
  with the torus in a connected reductive group. Thus an element
  commuting with all torus points belongs to the torus.
  `centralizerLeTorus_of_inner` applies this observation to the image of
  a strongly regular point under the twist and conjugation. The
  centralizer is abelian because the original one is a torus, and it
  contains all points of the image torus.
* `central_of_coverPoints` promotes centrality on geometric points to
  scheme-theoretic centrality by density. A lift to the simply connected
  cover has central commutators by the central isogeny property, so it
  is central by triviality of the second centre modulo the centre.
  `cochain_difference` applies this to $u'(\sigma)u(\sigma)^{-1}$ for
  cochains inducing the same twist.
* `invariant_of_conjugator` lifts $k\sigma(k)^{-1}$ into the simply
  connected torus at the target, using the centralizer condition.
  Injectivity of the inclusion gives the cocycle identity and local
  constancy. `quasiSplitPart_transport` takes $k$ carrying the image
  for a choice $c$ to the image for $b$. Pairing this cocycle with the
  restriction of $s_{T_b}$ gives a unit $w$. At the point `c.imageInG`, the
  ordinary $\Delta_{\mathrm{III}_1}$ for $b$ is $w^{-1}$, while that
  for $c$ is $1$. The quasi-split independence theorem at this common
  point therefore gives $Q(b)=Q(c)w$, where $Q$ is the product of the
  other four factors.
