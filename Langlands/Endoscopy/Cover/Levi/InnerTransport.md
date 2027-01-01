# The orbit datum under an inner twist of the inclusion

`LeviInnerTransportStatement` makes explicit the identification in
Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), p. 1279, Fact 6.1.5, using Definition 6.1.2
and Remark 6.1.3 on p. 1278. This module states the assertion without
proving it.

Over a separable closure $K/F$, take inner twists
$\xi:(G_0)_K\to G_K$ and $\varphi:(M_0)_K\to M_K$ in the sense of
`MW.InnerGalois`. They must intertwine the two twisted Levi inclusions.
The source obtains this situation with $G_0$ and $M_0$ quasi-split in
Lemma 6.1.4. Once the square is given, the comparison works for arbitrary
inner forms over any field.

For a maximal torus $S_0$ of $M_0$ and a maximal torus $S$ of $M$,
`LeviMaximalTorus.IsTransport` asks for the isomorphism
$e:(S_0)_K\to S_K$ induced by $\varphi$ followed by conjugation by a
point of $M(K)$. `IsLeviOrbitTransport` requires such a comparison at
every pair of tori and specifies the map $f$ on compatible families by

$$
(f(x))_{S_0}=\{\alpha\circ e:\alpha\in x_S\}
$$

for **every** such $e$. This compares entire orbits, allowing different
orbits to have equal sums. The statement asserts existence and uniqueness
of this bijection from the limit for $M$ to that for $M_0$.

Given abelian quotients $q_0:M_0\to A_0$ and $q:M\to A$, there is a
unique $F$-isomorphism $h:A_0\to A$ with $h_K\circ(q_0)_K=q_K\circ\varphi$.
For any two realizations of the limit data, $f$ commutes with the Galois
action and sign, and their labels satisfy
$D_0(f(x))=h_K^*D(x)$. This contravariant convention agrees with the
pullbacks in Lemma 6.1.1(3). Finiteness and the realizations themselves
are the subject of `LeviOrbitLimitStatement`.

For the mathematical origin of these conditions, the derived group is
characteristic and inner automorphisms act trivially on the abelian
quotient, so the quotient isomorphism descends. Over $K$ the torus
comparison exists by conjugacy of maximal split tori. It transports roots
and intertwines the Weyl groups by the commuting square. Changing a
conjugator has only the effect of a normalizer element, which preserves
the orbit. The same argument applies to Galois translates because the
discrepancy on $M_0$ is inner. For a discrepancy realized fppf locally,
the transporter of the torus embeddings is a torsor under a smooth torus,
so a conjugating point exists over $K$. Negation commutes with pullback,
and pulling back the sum in Lemma 6.1.1(2) gives the label identity.
