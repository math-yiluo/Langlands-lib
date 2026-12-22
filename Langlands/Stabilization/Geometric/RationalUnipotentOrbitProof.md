# Central normalization on the rational unipotent fibre

`Langlands.Stabilization.Geometric.rationalUnipotentOrbit` proves
`RationalUnipotentOrbitStatement`. Write $E$ for the central embedding,
and $x,s$ for the given rational point and semisimple part.

## Detecting the rational unit

`RationalOrbit.unipotent_normalize_iff` shows that $E(z)^{-1}x$ is
unipotent exactly when $E(z)=s$. Indeed, in one direction $x$ is then
the product of the central semisimple $E(z)$ and a unipotent point, so
uniqueness of the Jordan factor applies. In the other direction cancellation
in the given Jordan decomposition suffices.

By `RationalOrbit.semisimple_orbital`, the semisimple label of the orbit
is the orbit of $s_S$. The set $S$ contains an infinite place, so
`rationalTorusFibre` identifies membership over the identity with a unique
rational torus lift of $s$. To show that the lift is a central unit,
`GlobalKGroup.BoundedOutside.descent` maps each compact subgroup witnessing
boundedness of $s$ through the continuous localization map to the adelic
coefficient model. `mem_centralUnits_iff_bounded` then applies by
hyperspeciality outside $S$. In the converse direction injectivity of
the torus embedding gives uniqueness even among all rational lifts.

If a conjugate of $x$ equals $E(t)x$, the corresponding semisimple factors
agree by compatibility with conjugation and central translation.
Thus the class stabilizer for $x$ is contained in the class stabilizer
for $s$, which `rationalTorusFibre` identifies with the trivial group in
the identity fibre.

## Comparing the tests

Write $u=E(z)^{-1}x$ with $E(z)=s$. At an outside place, conjugating $x$
gives $E(z)_v$ times the same conjugate of $u$. Since $E(z)_v\in K_v$,
membership in $K_v$ is equivalent for the two conjugates.

On $S$, both $x_S$ and $s_S$ belong to the height domain by the boundedness
hypotheses. Thus so does $s_S^{-1}x_S$, which the given local Jordan
decompositions identify as unipotent. The diagonal map commutes with the
central embeddings by `GlobalCentralTorus.embedAt_rationalAt`. In any
unipotent lift $w h x_S h^{-1}$, the combined translation by $w z_S$
must therefore be trivial by `unipotentOrbit`. This leaves a conjugate
of $u_S$ by the same $h$. Conversely any such conjugate belongs to the
orbit by taking $w=z_S^{-1}$.
