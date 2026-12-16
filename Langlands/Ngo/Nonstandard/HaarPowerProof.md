# Changing the integral multiple in Haar transport

`Langlands.Ngo.Nonstandard.haarPower` proves
[`HaarPowerStatement`](HaarTransport.md). Let $f,g:G\to H$ be continuous
homomorphisms of second-countable locally compact Hausdorff groups with their
Borel spaces, with $H$ commutative. Write $P_m(y)=y^m$. Suppose that $P_m$
and $P_n$ each act bijectively on some compact open subgroup of $H$, possibly
different for the two powers. If $P_m\circ f=P_n\circ g$, then for every pair
of measures $\mu,\nu$, matching along $f$ is equivalent to matching along $g$.

## Composing with one power

The main step, `IsLocalPowerAutomorphism.matchesHaar_iff`, compares $f$ with
$P_m\circ f$. Fix a compact open subgroup $V$ on which $P_m$ is a bijection
to $V$. Commutativity of $H$ makes $P_m$ a homomorphism. For any Haar measure
$\nu$ on $H$, the equality $P_m(V)=V$ witnesses that $\nu$ matches itself along
$P_m$. Thus [`MatchesHaar.image_eq`](HaarTransportProof.md) gives
$$
\nu(E)=\nu(P_m(E))\qquad(E\subseteq V).
$$

In either direction a match supplies Haar measures and a compact open subgroup
of $G$. `MatchesHaar.exists_subgroup_le` allows us to intersect that subgroup
with $f^{-1}(V)$. The intersection $W$ is compact because open subgroups are
closed. Injectivity restricts to $W$, the image under the matching map is open
by `IsCompactOpenIso.isOpen_image`, and the mass equality restricts by
`MatchesHaar.image_eq`. In particular $f(W)\subseteq V$, so the displayed
identity equates the two image masses.

* If $f$ gives the match, then $P_m\circ f$ is injective on $W$ and has open
  image there, since the restriction of $P_m$ to $V$ is an open embedding.
* If $P_m\circ f$ gives the match, then injectivity of the composite on $W$
  implies injectivity of $f$ there. Injectivity of $P_m$ on $V$ gives
  $$
  f(W)=P_m^{-1}\big((P_m\circ f)(W)\big)\cap V.
  $$
  Continuity of $P_m$ and openness of the composite image make this set open.

Hence $W$ witnesses the other match in each case. Applying this equivalence to
both powers reduces the assertion to equality of the composite homomorphisms,
which follows pointwise from $f(x)^m=g(x)^n$.

## Application to compatible measures

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
p. 25, before Theorem 1.12.7, and
[Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1),
Remark 17.7, p. 173, describe the local transport of centralizer measures.
The independence assertion is a consequence of this compact open normalization.
For two integral multiples $a,b$ of one rational character map, the common
multiple $ab$ corresponds to the powers $m=b$ and $n=a$. The local power
hypotheses for the particular tori must be verified separately.
