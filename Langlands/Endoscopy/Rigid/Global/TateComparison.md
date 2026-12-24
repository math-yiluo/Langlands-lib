# Correcting comparison cochains in Tate's diagram

`Index.TateComparison.cochain` gives a cochain in the middle term of
Tate's diagram, as used for the uniqueness of $\alpha(E,S)$ in Kaletha,
*Global rigid inner forms* (2018), §3.1. We work with full idèles $J(E)$
and write $p:J(E)\to C(E)$ for projection to idèle classes.

For two `TateCocycle` representatives $c,d$, a `TateComparison` gives
comparison cochains $A(q)$ on idèle classes and $U(q,w)$ on idèles at
places $w\in S_E$. The identities in `classes` and `entries` say that
their differentials are the respective images of $c/d$. Hence the
mismatch $f(q,w)=p(U(q,w))/A(q)$ is a one-cocycle.

On an orbit $Q/D_v$, evaluation at the identity coset restricts $f$ to
a one-cocycle of $D_v$ with values in $C(E)$. The lemma
`class_coboundary` applies `RelativeWeilGroup.exists_eq_div_of_cocycle`
over the fixed field of the embedded subgroup. Given a trivialization
$z$ at the identity coset, `TateSection.transport` defines

$$
m(w)=s(w)z/f(s(w),w)
$$

for the section $s$. Applying the one-cocycle identity to the two
factorizations of $q s(q^{-1}w)$ gives
$f(q,w)=q(m(q^{-1}w))/m(w)$. The argument works on each orbit
separately and `places_coboundary` combines the resulting functions.

Choose an idèle $M(w)$ above $m(w)$. The corrected cochain is

$$
U'(q,w)=U(q,w) M(w)/q(M(q^{-1}w)).
$$

Its projection is precisely $A(q)$ for every $w$, so it takes values in
`TateValue`. Cancellation of the extra terms gives the original
differential, as `cochain_spec` verifies. Thus `class_eq` gives equality
of the two cohomology classes in the middle term.
