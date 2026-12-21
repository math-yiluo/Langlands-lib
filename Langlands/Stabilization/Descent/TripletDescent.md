# The three presentations of the triplet sum

`TripletDescentStatement` combines the two changes of summation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.5, printed pp. 709–710. The inputs describe a finite family
of triplet classes and a finite list of outer Levi summands. The indices
of representatives and the sets of parameters within the summands have
no finiteness assumption.

For an outer index $k$, `LeviSeries` fixes the endoscopic Levi datum
$E_k$, its global data $B_k$, the relative character lattice and its
Galois and twist actions. The basis is permuted by Galois. The
`LeviParameterFamily` supplies representatives $D_k(y)$ with global data
$A_k(y)$ and compatible restrictions of characters over the set $S_k$
of twisted conjugacy parameters. In the notation of `TorusParameter`,
$\pi_k$ takes twist-fixed points to twisted conjugacy parameters. The
lifted set `Fixed` is $\pi_k^{-1}(S_k)$ and `project` is the restriction
of $\pi_k$. This is the change of parameters from vol. 1, I.3.3 (2),
printed p. 61. The Weyl denominator $w_k$ is the index of the Levi dual
group inside the given lift of the fixed Weyl group.

Write $p$ for the map from representatives in (1) to classes and $q$ for
the map $(k,y)\mapsto q(k,y)$ from representatives in (2) to classes.
`TripletBlock.Presents` prescribes the three actions on the fibres of
these maps. The class representative and the representative at $(k,y)$
may use different matrices and character lattices. `LeviSeries.Transport`
requires injective maps identifying the subgroups in the Weyl and barred
centre indices, isomorphisms of split lattices respecting the twists,
topological group isomorphisms for the groups in the Levi component
orders, and bijections of its two cohomological kernels. This gives
explicit hypotheses for comparing representatives. The statement does
not construct the families, the actions or the transport maps from
endoscopic classification.

All three representative sets are finite. For any complex function $f$
on the classes, the sum of `TripletBlock.firstWeight` times $f\circ p$
equals
$$
\sum_k \frac{i(B_k)}{w_k}\sum_{y\in S_k} i'(A_k(y),B_k) f(q(k,y)),
$$
and this in turn equals
$$
\sum_k \frac{i(B_k)}{w_k}\sum_{x\in\pi_k^{-1}(S_k)}
  i_{E_k}(D_k(\pi_k x)) f(q(k,\pi_k x)).
$$
The three factors are `mwCoefficient`, `iPrimeLevi` and `iLevi` from
`Coefficient.Global`. The determinant adjustment in the primed factor
is the one in vol. 2, VI.6.2, printed p. 706.
