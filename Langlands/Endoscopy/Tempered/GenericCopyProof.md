# Detecting the generic image

The theorem `genericCopy` proves `GenericCopyStatement`: for a
representation $R$ with a finite irreducible splitting `D`, a nonzero
equivariant map $j:\pi\to R$ from an irreducible representation $\pi$ with
a nonzero $(U,\chi)$-Whittaker functional gives a nonzero Whittaker
functional on $R$; and if the Whittaker space of $R$ has dimension one,
every equivariant map $k:\sigma\to R$ from a generic irreducible $\sigma$
has image inside $j(\pi)$. The argument is linear algebra together with
Schur's lemma. Of the splitting it uses only the projections `D.proj`, the
reconstruction formula `D.total` and the irreducibility `D.irr` of the
summands.

## A left inverse and a detecting functional

The private lemma `retract_irreducible` produces an equivariant left
inverse $p:R\to\pi$ of $j$. Since $y=\sum_a \iota_a(\mathrm{pr}_a\, y)$ for
every $y\in R$ by `D.total`, if every composite $\mathrm{pr}_a\circ j$
vanished then $j$ would vanish; so some $\mathrm{pr}_a\circ j$ is nonzero.
Both $\pi$ and the summand $V_a$ are irreducible, so Mathlib's Schur lemma
`Representation.IsIrreducible.bijective_or_eq_zero` makes this composite
bijective. With $e:\pi\simeq V_a$ the resulting equivalence,
$p=e^{-1}\circ \mathrm{pr}_a$ satisfies $p\circ j=\mathrm{id}_\pi$.

The private lemma `detects` adds a Whittaker functional. Choose a nonzero
$\ell$ in the Whittaker space of $\pi$ and pull it back along $p$ with
`Whittaker.functionalsComap`; this gives $\Omega=\ell\circ p$ in the
Whittaker space of $R$. Since $\Omega(j(y))=\ell(y)$, the functional
$\Omega$ is nonzero on the image of $j$, and it vanishes on the kernel of
$p$.

## The two assertions

Applied to $j$, the lemma `detects` gives $p$ and $\Omega$. The functional
$\Omega$ is nonzero, which is the first assertion.

Assume the Whittaker space of $R$ has dimension one, and let
$k:\sigma\to R$ be equivariant with $\sigma$ irreducible and generic. Put
$E=k-j\circ p\circ k$. Then $p\circ E=p\circ k-p\circ k=0$, so $E$ takes
values in the kernel of $p$. If $E$ were nonzero, `detects` applied to $E$
(with $\sigma$ in place of $\pi$) would give a Whittaker functional
$\Lambda$ on $R$ with $\Lambda(E(z))\neq 0$ for some $z$. By
`finrank_eq_one_iff_of_nonzero'`, dimension one makes $\Lambda=c\,\Omega$
for a scalar $c$, so $\Lambda(E(z))=c\,\Omega(E(z))=0$ because $E(z)$ lies
in the kernel of $p$, a contradiction. Hence $E=0$, that is
$k(z)=j(p(k(z)))$ for every $z$, and the image of $k$ lies in the image of
$j$. The case $k=0$ needs no separate treatment.
