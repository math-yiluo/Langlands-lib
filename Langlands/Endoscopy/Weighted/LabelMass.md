# A reduction mass on the Levi orbit of a graded list

The normalization in Waldspurger, *Endoscopie et changement de
caractéristique*, §3.1.1(1), preprint p. 29, motivates a numerical
function on the graded lists of *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, §7.1, pp. 1809–1811.

Fix a finite field $k$, a Levi root subset $S$ and a list $l$ of depths
and toral vectors over $\bar k$. For each tame operator $\tau$ with
trivial first coordinate, take all $a$ in the Levi Weyl group satisfying
$$
  (r,Z)\longmapsto (r,\tau_r\circ Z\circ a^{-1})
$$
entrywise with the list unchanged. Here $\tau_r$ is `τ.onGrade r`.
`labelInertia S l` is the set of these integral character maps for all
such $\tau$. Take their common rational fixed space `labelInertiaFixed`.
For $d$ its dimension, `labelMass S l` is $(\# k)^{-d/2}$.

`LabelMassStatement` says that for a Levi Weyl element $w$, every such
map $a$ gives a map $b$ for $wl$ with $bw=wa$, and that $w$ transports
the common rational fixed space onto the one for $wl$. In particular
`labelOrbitMass`, computed on a chosen orbit representative, equals the
mass computed on any representative.

No regularity or realization is needed for this invariance. Identifying
the set of maps with the actual inertia image in a character chart
requires a separate comparison with a labelled Galois action.
