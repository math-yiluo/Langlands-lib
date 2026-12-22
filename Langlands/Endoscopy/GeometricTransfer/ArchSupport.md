# Archimedean distributions over semisimple sets

For a set $O$ of rational points in a twisted group, `overSemisimple`
uses the points $v s$ with $s\in O$ twisted semisimple and $v$ a
unipotent rational point centralizing $s$. This gives a direct support
condition without choosing coordinates on the set of semisimple classes.
The definitions follow Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.5.2, pp. 120–122, and I.5.5–7,
pp. 130–134.

* `ArchIntegrals.sourceOver` takes the continuous dual of the invariant
  quotient with finite rational orbit support over $O$.
* `auxiliaryOver` takes the continuous dual of the individual orbital
  quotient on the auxiliary extension, with the orbit and semisimple
  support conditions pulled back from the group downstairs.
* `stableOver` takes the continuous dual of the stable quotient supported
  over $O$ downstairs. The intended geometric application takes $O$ to
  be a finite union of stable semisimple classes. For arbitrary $O$ this
  definition imposes just the indicated support condition.

All three spaces are zero for $O=\varnothing$. For `sourceOver_eq` and
`auxiliaryOver_eq`, suppose given finite representatives for the
semisimple classes and the unipotent classes in their centralizers, as
in `OrbitRepresentatives`. The finite orbit theorem in
`SemisimpleSupport` gives a finite cover of the full set over $O$.
On the auxiliary extension pull the cover back by the projection.
In either case the finite orbit condition follows from prescribed
support alone.

`stableOver_iff` applies the supported factorization criterion of
`ArchQuotients` to the inverse image of the set over $O$. An auxiliary
distribution factors uniquely through the stable quotient on this
support if and only if it kills every test with zero stable orbital
integrals. Given the representatives above, `forgetStable` embeds the
stable space into the auxiliary one by precomposition with stabilization.
The support condition is unchanged on raw tests and surjectivity of
stabilization gives injectivity.
