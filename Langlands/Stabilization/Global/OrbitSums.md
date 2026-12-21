# Vanishing from the orbit sums at the leading triples

`LeadingOrbitSumsStatement` isolates the finite argument shared by the
proofs of Arthur's Lemma 3.5.2, Proposition 3.5.1 and Corollary 3.5.3.
It applies after isolation of the orbits by test functions.

## The finite implication

Let $B$ be a finite set of indices $i$. Each has a finite fibre $F_i$ in a
set $X$, with nonnegative real coefficients $c(a)$ on the fibres. Write
$C_i=\sum_{a\in F_i} c(a)$. At each place $v$ of a finite set $V$, take a
weight $w_i(v)$ in a partially ordered set. For each $i$ take a finite
set $T_i$ of terms. The equation for $i$ is
\[
  \sum_{t\in T_i} C_{s(t)}\left(\prod_{v\in V} n(t,v)\right)\gamma(t)=0.
\]
Here $s(t)$ belongs to $B$, $\gamma(t)>0$ is real, and $n(t,v)$ is complex.
The source $s(t)$ can occur several times. Require the following properties.

* Every $T_i$ contains a term of source $i$ with all local factors nonzero.
* Whenever $n(t,v)\ne 0$ for $t\in T_i$, one has $w_i(v)\le w_{s(t)}(v)$.
  At equality $n(t,v)$ is strictly positive real. Lean uses `ComplexOrder`,
  in which $0<z$ requires $\operatorname{Im}z=0$ and $\operatorname{Re}z>0$.

The conclusion is $c(a)=0$ for every $a\in F_i$ and $i\in B$.

## Correspondence with the orbit equations

In Arthur §3.5, $B$ is a finite $\tau$-equivalence class of pairs
$(G_S,\pi_S)$, and $C_i$ is the localization sum on p. 161. Use the
orbit of the leading triple $\tau_{\pi_S}$ for the equation at $i$.
In (3.5.11), $t$ records the indexing datum, representation and triple
contributing to this orbit. The product is $n(\pi_S,\tau_S)$, and
$\gamma(t)$ retains the positive multiplicity adjustment $\gamma_{G_S}(\tau_S)$.
One can omit terms with zero product. In the local (3.5.8) take a single
place and singleton fibres.

The local order compares the norm of the exponent first, then the Levi
dimension in reverse order. On the leading triple the local value from
(3.5.5)–(3.5.6) and p. 157 is $\dim(\xi_\pi)/|R(\sigma_\pi)|$.
Arthur orders words lexicographically on p. 162. The implication here uses
only coordinatewise comparisons since a nonzero product forces every
factor to be nonzero. In the supplementary case (3.5.12) the chosen
leading triples have trivial $R$-element at the distinguished place,
which explains why equations only for these orbits suffice.

This module states the algebraic implication. Its hypotheses leave the
actual character expansions, finiteness, order bounds, and isolation of
orbits on compatible families to the representation-theoretic argument.
It makes no assumption of a packet decomposition.

## Source

Arthur, *The Endoscopic Classification of Representations*, §3.5, printed
pp. 156–164, (3.5.5)–(3.5.8) and (3.5.9)–(3.5.12), especially the
maximality arguments on pp. 160 and 162–164.
`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
