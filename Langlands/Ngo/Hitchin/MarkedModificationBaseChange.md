# Pulling back a marked modification

Ngô, *Le lemme fondamental pour les algèbres de Lie* (Publ. Math. IHÉS
111, 2010), p. 98, Proposition 5.5.1, compares a family of modifications
at infinity with the maps on geometric fibres. `MarkedModificationBaseChangeStatement`
is an auxiliary assertion about the squares used for this comparison.

Let $z\colon Z\hookrightarrow S$ be a closed immersion and $Q$ a modification
square on $S$, marked by $M$ along $z$. Given $f\colon S'\to S$ and any
cartesian square over $z,f$ with projections $b\colon Z'\to Z$ and
$z'\colon Z'\to S'$, the following data exist.

* `ModificationSquare.PullbackConditions` holds for $Q,f$. The pullbacks
  of the two pieces $U,D$ are open and étale over $S'$, respectively, and
  the pullback of $K$ with its two arrows is their fibre product. The
  étale piece induces an isomorphism over the reduced complement of the
  new open piece. `ModificationSquare.baseChange` uses exactly these
  pullbacks, as in `IsTestModification`.
* This square has a marking $N$ along $z'$ satisfying
  `IsMarkedModificationPullback`. Its lift of $Z'$ to the étale piece
  projects to $M.d\circ b$, and its parameter and overlap unit are the
  pullbacks of $M.t$ and $M.u$. In particular the pulled-back parameter
  cuts out the new lifted mark on all scheme-valued tests.

There is no flatness hypothesis. The complement in the excision condition
is formed with its reduced structure **after** base change. The equation
of the lifted mark concerns the full base change of $Z$.
