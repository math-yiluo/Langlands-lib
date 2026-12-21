# The comparison cocycle in the Weil factor

`Langlands.Stabilization.Ordinary.Local.InverseWeilFactorStatement` is
the calculation of the cocycle for $\Delta_2=\Delta_{III_2}$ in Arthur,
*A stable trace formula III*, proof of Lemma 6.2, pp. 79–81. It starts
with two given homomorphisms on the Weil group and an inverse square
correction. It constructs the two homomorphisms for the inverse data
and compares their quotient with the original one.

## The two cochains

Use an abelian topological group $T$ for the complex dual torus,
embedded by $\iota$ into a group $H$ modelling the ambient $L$-group.
The group $W$ acts on $T$ by automorphisms. Write $C$ for the subgroup
of $W\to T$ consisting exactly of continuous crossed homomorphisms.

Langlands and Shelstad, *On the definition of transfer factors*, §2.5,
p. 16, and §2.6, p. 19, give the product
$$
r(w)=s(w)\prod_{i\in I}D_i\big(\chi_i(v_i(w))\big).
$$
Here $i$ combines a root orbit up to sign with a coset representative.
The map $v_i$ represents $w\mapsto v_0(u_i(w))$ with values in the
corresponding $W_+$, $\chi_i$ is a character there, and $D_i$ is the
cocharacter corresponding to $\sigma_i^{-1}\lambda$.
The gauge change $s$ is a product of cocharacters evaluated at $-1$,
so $s(w)^2=1$. Use $D'_i,s'$ for $r'$ on the endoscopic side. The
common index set allows trivial cocharacters on either side, so it
can also accommodate a disjoint union of the two lists.

The statement permits arbitrary groups $U_i$, maps $v_i:W\to U_i$,
characters $\chi_i:U_i\to\mathbb C^\times$, homomorphisms
$D_i,D'_i:\mathbb C^\times\to T$ and square-one gauge factors.
It assumes continuity of both products. A bar on a cochain below
means replacing every $\chi_i$ by its inverse in this formula.

## Comparison

Suppose $\xi=\iota(r)n$ and $\xi'=\iota(r')n'$ are homomorphisms
$W\to H$. Assume conjugation by $n(w)$ induces the action of $w$
on $T$ and every $n(g)n(h)n(gh)^{-1}$ has square one. Suppose also
that $\iota(b)=n'n^{-1}$ for a continuous $b:W\to T$ and that the
correction is $z=\iota(b)^{-2}$, as in the conclusion of
[`AuxiliaryTwistStatement`](AuxiliaryTwist.md) on a torus section.
These products are pointwise.

Then $\eta=\iota(\bar r)n$ and $\eta'=z\iota(\bar r')n'$ are group
homomorphisms and there exist $a,a'\in C$ such that
$$
\xi'=\iota(a)\xi,\qquad \eta'=\iota(a')\eta,\qquad a'=a^{-1}.
$$
Consequently every character of $C$ takes inverse values on $a'$ and
$a$. In Langlands–Shelstad §3.5, p. 27, one uses the character
obtained by passing to cohomology and evaluating the local Langlands
pairing at a torus point. The statement concerns the comparison before
passage to cohomology. It does not construct that pairing, the original
embeddings or their normalizer representatives. Continuity is asserted
for the quotient cocycles, with no topology required on $H$.
