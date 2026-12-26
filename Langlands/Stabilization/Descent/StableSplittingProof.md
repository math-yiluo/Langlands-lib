# Counting the stable classes of a local geometric orbit

`Langlands.Stabilization.Descent.stableSplitting` proves
`StableSplittingStatement`, the arithmetic splitting step for
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.1, p. 693. The argument works with the identity component of
each twisted centralizer. This suffices because the identity component is
contained in the stable centralizer
(`Langlands.Stabilization.TwistedElliptic.Centralizer.neutral_le_stable`).

## Counting maps

Let $Y$ be finite and let $f\colon\Gamma\to Y$ be locally constant.
Suppose $f(a)=f(b)$ implies $f(ca)=f(cb)$ for every $c$. Then
$U=f^{-1}(f(1))$ is an open subgroup and
$$
f(a)=f(b)\quad\Longleftrightarrow\quad a^{-1}b\in U.
$$
Consequently $f$ induces an injection $\Gamma/U\hookrightarrow Y$.
For each possible $U$ there are only finitely many functions on these
cosets. Hence `finite_maps` reduces the count to open subgroups of
index at most $|Y|$ with finite quotient set. For finite $\Gamma$
this is immediate. For the absolute Galois group of a characteristic
zero nonarchimedean local field, `local_bound` uses the fixed field of
$U$. It is finite over $F$, its degree equals the index of $U$, and its
fixing subgroup recovers $U$. The required finiteness follows from
`Langlands.LocalField.finiteSubextensionsBoundedDegree`.

## Transport and components

Write $C_p$ for the full twisted centralizer of $p$ and $N_p$ for the
image of $C_p^\circ(\bar F)$ in $G(\bar F)$. If
$x^{-1}p\theta(x)=q$, then conjugation by $x$ takes $N_q$ into $N_p$.
Here one needs this fact for an arbitrary geometric transporter with
rational endpoint. The proof adapts the schematic transport argument
of `Langlands.Stabilization.TwistedElliptic.StableConjugacyProof`. The
fixed point equations give transport of the full centralizers on all
test schemes over $\bar F$. Conjugating the universal point of
$C_q^\circ$ over $\bar F$ thus gives a map to $C_p$ from a connected
scheme. It takes the identity to the identity, so it factors through
the open identity component. Evaluation gives `neutral_conj`. In
particular, taking $q=p$, the group $C_p(\bar F)$ normalizes $N_p$.
The subgroup $N_p$ is Galois invariant by functoriality.

`finite_components` adapts the base change argument in
`Langlands.Stabilization.TwistedElliptic.StableIndexProof`. For each
element of $Y=N_p\backslash C_p(\bar F)$ choose a lift to the rational
points of $C_p$ after extension to $\bar F$. Equal images of two lifts
in the finite rational component quotient
(`Langlands.GroupScheme.IdentityComponent.rationalComponentProjection`)
put their difference in the identity component. Compatibility of the
identity component with base change puts the original difference in
$N_p$, giving an injection of $Y$ into that finite quotient.

## Boundaries distinguish the chosen classes

For each stable class in the geometric orbit, choose $q$ and $x$ as above.
Rationality of the endpoint implies $b_x(\sigma)=x\sigma(x)^{-1}$ belongs
to $C_p(\bar F)$. Its image in $Y$ defines a locally constant function
of $\sigma$ by local constancy of the action on the geometric point $x$.
The identity
$$
b_x(\rho\sigma)=b_x(\rho)\rho(b_x(\sigma))
$$
and the two invariances of $N_p$ give the translation property in
`finite_maps`.

If $x,y$ give equal functions, then $b_y(\sigma)b_x(\sigma)^{-1}\in N_p$
for all $\sigma$. Conjugating this element by $x^{-1}$ gives
$b_{x^{-1}y}(\sigma)\in N_q\subseteq I_q(\bar F)$. Thus $x^{-1}y$ is a
stable transporter between the endpoints. Since stable conjugacy is an
equivalence relation, the two classes coincide. This proves injectivity
for the chosen representatives and concludes the count.
