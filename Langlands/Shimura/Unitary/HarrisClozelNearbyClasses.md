# Nearby unitary and twisted classes

This module derives two local conjugacy results for the transfer in Clozel,
*Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Lemme 4.10, p. 128.
It uses the section and small square roots of `HarrisClozelRegularSlice`.
Here $G=\mathrm{GL}_n(E)$, $\theta$ is the continuous involution on units
obtained from the algebra involution and inversion, $U=G^\theta$ and
$N(x)=x\theta(x)$. Write $T_g(x)=g^{-1}x\theta(g)$.
All statements about nearby families hold eventually along the given filter.

## Recognizing unitary points of the section

Let $a\in U$ be regular semisimple and let $r=a t^2$ be regular semisimple
with $t\to1$ commuting with $a$. Suppose $d^{-1}r d=\theta(r)$ with
$d\to d_0$ and $d_0$ commuting with $a$. Then $d a d^{-1}$ and $a$ both
commute with $r$, hence with one another. Equivalently $d^{-1}a d$ commutes
with $a$. Apply `small_conj` to $d_0^{-1}d$ to see that $d$ commutes with
$a$. Thus it also commutes with $r$, giving $\theta(t)^2=t^2$. Local
uniqueness of the square root gives $t\in U$. This is `force_fixed`.

A second use of uniqueness gives `anti_root`. If $p\to1$ commutes with
$a$ and $\theta(p)=p^{-1}$, the small square root $q$ of $p$ satisfies
both properties. Compare $a^{-1}qa$ with $q$, and $\theta(q)$ with $q^{-1}$.

## Correcting ordinary conjugators

* In `near_unitary`, let $x\in U$ tend to $a$ with the coefficients of
  $r$. Choose $g\to1$ with $g^{-1}rg=x$. Then $p=g\theta(g)^{-1}$ satisfies
  the equation for $d$ above, so $p$ commutes with $a$ and $t\in U$.
  Also $\theta(p)=p^{-1}$. With $q$ as in `anti_root`, the conjugator
  $q^{-1}g$ is unitary and still carries $r$ to $x$ since $q$ commutes with $r$.
* In `near_twisted`, take $a=N(\delta)\in U$ and $x\to\delta$ with
  $N(x)$ having the coefficients of $r$. Choose $g\to1$ with
  $g^{-1}rg=N(x)$ and put $d=T_{g^{-1}}(x)$. Then $N(d)=r$ and
  $d\to\delta$. The identity $d^{-1}N(d)d=\theta(N(d))$ also shows
  that $\delta$ commutes with $a$. Thus `force_fixed` applies. Now
  $s=\delta t$ satisfies $N(s)=r$ by `norm_mul`, and $p=s^{-1}d$
  belongs to the commutative centralizer of $a$. Equality of the norms
  gives $\theta(p)=p^{-1}$. The root $q$ gives $T_{q^{-1}}(s)=d$,
  so $T_{q^{-1}g}(s)=x$ with $q^{-1}g\to1$.
