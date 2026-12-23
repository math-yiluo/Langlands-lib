# Simultaneous support lifts for a permutation of orbits

`OrbitExchange` gives a sufficient condition for comparing support steps in
the twisted geometric calculation of AGIKMS, arXiv:2410.13504v3, §4.3,
pp. 84–86. The argument here uses compact open cutoffs in the case where
the operator transports supports directly.

Use a model by smooth functions induced from a closed subgroup $P$ of a
locally compact nonarchimedean group $G$ with compact $P\backslash G$.
Write $U_i$ for the union of the first $i$ orbits of $Q$ in the given
ordering. The orbit of index $i$ is $U_{i+1}\setminus U_i$. Assume that
$\theta$ sends elements over this orbit to elements over the orbit of index
$\tau i$, and that $Tx$ vanishes at $\theta g$ precisely when $x$ vanishes
at $g$.

* `OrbitExchange.lower` detects vanishing on the new orbit by testing the
  transformed section on its partner.
* `OrbitExchange.lift` starts with $x$ supported in $U_{i+1}$. Its projected
  support outside $U_i$ is compact. The projection of the inverse image
  under $\theta$ of the points over $U_{\tau i+1}$ is an open neighborhood
  of this compact set. The orbit condition makes membership independent
  of the chosen representative. A finite union of compact open neighborhoods
  inside this open set cuts $x$ down to $z$ agreeing with it off $U_i$.
  Then $y=x-z$ belongs to the lower step and $T(x-y)$ to the partner's
  upper step.
* `GLComplex.Columns.exchange_of_orbits` applies both results in the
  column model. When the operator is involutive and the permutation is the
  one prescribed by the columns at a stable cut, `Columns.exchange`
  descends these two conditions to the normalized Jacquet module.

The construction does not require the chosen total order to be preserved by
the permutation. It leaves the comparison of twisted fixed pieces separate.
