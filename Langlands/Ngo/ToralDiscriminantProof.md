# The discriminant on the split quotient

`Langlands.Ngo.toralDiscriminant` proves `ToralDiscriminantStatement` for
the split quotient of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.1, pp. 8–9 and §1.10, Lemma 1.10.1, p. 20. The argument for reducedness
uses divisibility and reflection symmetry in the full character lattice.

Let $B=\operatorname{Sym}_k(k\otimes_{\mathbb Z}X)$, $A=B^W$, and let
$D$ denote the discriminant in $A$. Its image in $B$ is the product of the
forms $\ell_i$ over all roots. By `toralRootPrime` each form is prime, and
$\ell_i$ divides $\ell_j$ exactly when the indices coincide or their roots
are opposite. Hence $D$ is nonzero. Both rings are domains, so it is a
nonzerodivisor.

## Multiplicity along a root hyperplane

For a root $i$, let $s_i$ be its reflection. Modulo $(\ell_i)$, the two maps
from $B$ obtained by applying $s_i$ or the identity before reduction agree
on all character forms by the reflection formula. Thus `toralAlgHom_ext`
shows that the maps agree everywhere. If an invariant $a$ is $\ell_i y$,
then $s_i(\ell_i)=-\ell_i$ and cancellation gives $s_i(y)=-y$. Reducing this
equality gives $2\bar y=0$. Since a root exists, `GoodCharacteristic.two_ne_zero`
allows cancellation of two over $k$. Consequently $\ell_i^2$ divides $a$.

## Radicality in the invariants

Suppose $D$ divides $a^n$ in $A$. Each $\ell_i$ divides $a^n$ in $B$, so
primality and the preceding argument give $\ell_i^2\mid a$ for every $i$.
`root_prod_dvd` proves by strong induction that every subproduct of the
root forms divides $a$. For a nonempty index set, remove one index $i$ and
its opposite if present. By induction write $a=Fz$ with $F$ the remaining
product. No factor of $F$ is divisible by $\ell_i$. Primality then gives
$\ell_i^2\mid z$, enough to restore both removed factors or just the one.

Taking the full product gives $a=Dy$ in $B$. For each Weyl element $w$,
$D w(y)=a=Dy$. Cancellation makes $y$ invariant, proving $D\mid a$ in $A$.
Thus the principal ideal in the invariant ring is radical.

## Regular opens

The zero ideal belongs to the basic open of $D$ in $\operatorname{Spec} A$,
which is therefore nonempty and dense by irreducibility. For the empty root
system, the product is one and this open is the entire base. In every case
the pullback is the basic open of the full product in $B$. A prime ideal
avoids that product exactly when it avoids every factor. The meet of the
basic opens is their set-theoretic intersection since the index type is finite.
