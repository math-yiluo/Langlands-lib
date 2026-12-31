# Quasi-split realization of a finite-stage based action

`diagramPinnedForm` proves [`DiagramPinnedFormStatement`](DiagramPinnedForm.md).
It realizes the prescribed action on a reduced based root datum $D$ over a
field $F$ of characteristic zero. The proof uses the full integral lattices,
so it also covers data with a central torus. In Waldspurger, *A propos du
lemme fondamental pondéré tordu*, §5.2, p. 148, this realization supplies the
quasi-split group $\bar H$ from the action on its pinned dual. Its torus
enters the rational cocharacter comparison of §5.3, p. 151.

## Factoring the action

Let $\Omega$ be the separable closure of $F$. The finite extension $L/F$
in the hypothesis may fail to be normal. Its normal closure $K$ in $\Omega$
is finite Galois over $F$. Restriction gives a surjection
$$
r\colon \operatorname{Gal}(\Omega/F)\longrightarrow \operatorname{Gal}(K/F).
$$
If $r(\sigma)=1$, every $x\in L$ lies in $K$ and satisfies
$\sigma x=r(\sigma)x=x$. The hypothesis on $\rho$ now gives
$\ker r\subseteq\ker\rho$. Thus `MonoidHom.liftOfSurjective` gives an action
$\psi$ of $\operatorname{Gal}(K/F)$ with $\psi\circ r=\rho$.

## Realization and direction of the comparison

[`DiagramFiniteForm.ofAction`](DiagramFiniteForm.md) realizes $\psi$ by a
quasi-split group over $F$ with pinning data over $K$. `DiagramFiniteForm.lift`
keeps that group and supplies geometric pinning data $d$ and an equivalence
$e$ from $D$ to the datum of $d$. Write $s(\sigma)$ for `pinningStar d σ`.
Substituting the factorization into the identity from `lift` gives
$$
e\circ\rho(\sigma)=s(\sigma)\circ e.
$$
The statement asks for the comparison in the reverse direction. We take
$e^{-1}$ and apply the simple-root equivalence for $e$ at the inverse image
of each geometric root index.

Write $f^\vee$ for the contravariant `coweightEquiv` of $f$. The forward
cocharacter map of the returned comparison is
$u=((e^{-1})^\vee)^{-1}=e^\vee$. Taking coweight maps reverses the order
of composition in the displayed identity, giving
$\rho(\sigma)^\vee u = u\,s(\sigma)^\vee$. Evaluate at
$(s(\sigma)^\vee)^{-1}y$ and apply $(\rho(\sigma)^\vee)^{-1}$ to obtain
$$
u\bigl((s(\sigma)^\vee)^{-1}y\bigr)=(\rho(\sigma)^\vee)^{-1}u(y).
$$
This is the required equivariance for the covariant actions.
