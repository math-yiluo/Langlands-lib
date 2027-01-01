# Choosing the change for the maximal endoscopic term

`ParticularNormStatement` formulates the global change on the parameter
coordinates of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.1.7, pp. 763–764, for the pinned maximal element of
VII.9.7, pp. 931–932. The central origins are those of vol. 1, III.6.2
(1) and (4), pp. 380–381. The module states the construction. It does
not prove it.

## Input at the two frames

Use the two `ParticularLift.Framed` presentations `A` and `D` on the
parent and child coordinates `C` and `B`. Write $Q=T_\theta$ for the
parent quotient torus, $S$ for the child's torus, $w:Q\to S$ for the
point map of `c : ConormChart`, and $q_D$ for the child conorm. The
hypotheses `Geometric A D c` require the following.

* The child quasi-split chart has trivial twist. The twist in the original
  triplet can be inner.
* The character and cocharacter transport along `c` takes `endoPairs 1`
  exactly to the geometric root pairs on $S$. The dual character is
  trivial at the pinned maximal element.
* For every Galois element $\sigma$, the discrepancy
  $d_\sigma=w^{-1}\sigma_S w\sigma_Q^{-1}$ belongs to the parent Weyl
  group acting on $Q$. This is the convention
  $\sigma_S w=w d_\sigma\sigma_Q$ in VII.1.7.

For a central geometric point $z$ of the child, the contracted product map
in the two trivializations should send $x$ to $u(x)=q_D(w(x)z)$.
`Origin A D c z` tests just the identity,
$$
 \mathrm{base}_D(\sigma)(q_D(z))=u(\mathrm{base}_A(\sigma)(1)).
$$
The `base` actions include the inverse central translations of the
inner forms, as in `ParameterCoordinates`. Weyl elements fix the image
of the centre, so the discrepancy does not enter this identity. When the
two translation cochains `inner.z` are trivial the first conclusion
provides this condition with $z=1$.

## Output and choice of the entry

The requested change $f:B\to C$ is endoscopic. Its shift, read by
`ParticularNorm.act` in the parent coordinates, is $d_\sigma$. The
witness `h : Aligned A D f` has exactly `h.c = c` and `h.z = z`.
In particular $f$ on torus parameters is inverse to $u$ after using the
two coordinate identifications. This specifies the map on every point.
The Weyl intertwining in `Change` then determines the Weyl embedding
since $f$ is onto and the parent action is faithful.

The geometric reason for the central subgroup condition in `Change` is
the root test of p. 764. Trivial twist on the child identifies its
centralizer reflections with the ordinary root reflections taking value
one at $w(x)z$. The central factor has no effect on root values. The
transported reflections are those of `markedReflections` with trivial
character. `EndoscopicTorus.signedReflections_eq_marked` compares this
set with the signed parent test, including the two possible values of a
norm root when its double is used. The generated subgroups are what
enter `PrenormParameters.Model.generated`.

For a system with `data` fixed, take `C = (data i).source` and
`B = (data (S.child i j).val).source` at the selected representative.
Use $f$ and its endoscopic property as the two entries `P.norm i j` and
`P.endoscopic i j` in `System.Parameters`. For an occurrence already
packaged with `P`, identification `P.norm i j = f` transports `h` to
that entry. Thus `ParticularLiftComparisonStatement` applies to the same
change. The frames, the torus comparison and the identification with the
entry of an existing occurrence require geometric input. No assertion is
made about arbitrary bijections of the torus parameter sets or a change
to the presentation, places or tests.
