# Substitution through the ambient dimension

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 375–379, defines the integer $N$ on elementary
triples, multiplies by the extension degree and takes a maximum over
factors. The lemma on p. 377 bounds this integer by $\dim G_{\rm SC}$
for triples obtained by descent. Vol. 2, VI.5.8, pp. 703–704, specifies
when the inductive comparison of VI.5.6 includes the upper endpoint.

`DescentRank.Weak T n` isolates the numerical hypotheses of that lemma.
The simple roots of the second group index components, possibly with
repetition. Each component has a profile for the multipliers of the
first coroots. A profile of cost zero needs no further witness.
Otherwise one `DescentStrict.Reduction` supplies the host and copy count
for `Fits`, and its total cycle dimension is at most $n$. The hypothesis
places no condition on saturation. In particular it involves neither a
parameter nor an identification of the host with a pinned folding.

The first part of `DescentWeakStatement` states $N(T)\le n$ under
these assumptions. `NonstandardBoundStatement` identifies the profile
cost, and the component inequality of `DescentStrictStatement`, with
`DescentRankStatement`, bounds its product with the orbit degree.
The supremum of the empty diagram is zero. The assertion applies also
at $n=0$, when it forces $N(T)=0$.

For example, with the orientation $C_3\to B_3$ in case (3) on p. 376
(the second group is $B_3$), the scales $(2,2,1)$ have profile `CB 3`.
This fits `oddA 3` with one copy, case (7) on p. 378. At degree one the
cost is $4\cdot 3^2-1=35$, the full dimension of $A_5$. Thus $35<36$
permits equality with the dimension. This tests only the numerical
conventions and supplies no realization of a descended pair.

For a triplet `X` outside both the quasi-split inner and particular cases,
the second part uses the exclusive endpoint `DescentRank.limit X`, equal
to $\dim G_{\rm SC}+1$. For a finite family of `Presentations.Row` at
common places, the component hypotheses put every row below that endpoint.
`NonstandardSubstitutionStatement` and `M.Below (limit X)` are still
required for the comparison. In particular the latter includes the
comparison at cost $\dim G_{\rm SC}$ itself. The conclusion equates the
second evaluation to the first on each row and in the sum with arbitrary
complex weights. VII.5.9 (1), pp. 830–831, uses this substitution and
invokes strict inequality. Here the justification for allowing equality
is the weak lemma of III.6.1 together with the induction order of VI.5.8.
Construction of the rows and their reductions is separate.

The retained sources are `moeglin-waldspurger-2016-twisted-stabilization-1`
(SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
