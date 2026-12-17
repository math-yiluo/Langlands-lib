# Constant terms on regular transfer rows

This is a conditional criterion for the relevant and irrelevant equations
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11 (1)–(4), pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The finite linear algebra below is derived from the transfer rows of
I.2.4, pp. 34–35, and the regular orbital comparison of I.3.1,
pp. 56–57. For restriction of auxiliary data and factors see I.3.3,
p. 60, and for the interpretation of both kinds of restriction see
I.3.4, pp. 62–63.

Take four [orbital quotients](../SimultaneousTransfer.md) $A,B,C,E$ in
chosen Haar coordinates. Write $c:A\to C$ and $r:B\to E$ for the source
and stable constant terms. Let $m$ describe transfer from $A$ to $B$ and
$n$ transfer from $C$ to $E$.

`Matching.Restricts` asks for a separating subset of the regular indices
of $n$. It allows this subset to be smaller than the full regular locus
of the Levi, since the ambient formula must also apply. For each index
$k$ in this subset choose an ambient regular index $j$, a scalar $b$, and
finitely supported vectors $w_i$ on the source Levi indices, with

$$
 E_k\circ r=b B_j,\qquad
 A_i=\sum_h w_i(h) C_h\circ c\quad (i\in\operatorname{supp}m_j),\qquad
 n_k=b\sum_i m_j(i) w_i.
$$

Here subscripts on spaces denote evaluations, and $m_j,n_k$ denote the
coefficient vectors. With compatible measures and representatives an
individual source comparison may use a single unit vector $w_i$.
Allowing weights makes the conversion of measures and representatives
explicit. The last formula concerns coefficients, including all index and
factor normalizations. It does not involve either transfer map.

`RowRestrictionStatement` first asserts $rT=Sc$ for any transfers $T,S$
realizing these rows. Consequently two occurrences of a shared Levi with
the same $S,c$ have identical restricted transfers. The criterion can also
be used with identity source map and an automorphism on the stable side.
In the second clause, `Matching.EmptyRestriction` asks for a set of
auxiliary evaluations detecting zero, each pulling back to a scalar times
a stable evaluation with zero coefficient vector. Then $rT=0$ without
introducing endoscopic transfer for the irrelevant Levi.

The orbital relations, comparison of coefficients and separation on the
selected loci remain geometric inputs. This criterion does not construct
a constant term on test functions or assert convergence of a formula for it.
