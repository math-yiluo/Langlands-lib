# Globalizing a proper Levi pair from a local torus

`MarkedLeviModelStatement` combines the change of torus model with the
construction of several copies of a marked pair. Its source is the
construction in J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §7, pp. 97–101, especially (7.4), (7.5) and Lemma 7.2(ii)–(v).

## Starting data and change of model

Let \(E/F\) be a Galois extension of number fields and \(P\) a full finite
place, so the completed extension has the full global degree. Write \(V\)
for the completion of \(F\). Take a quasisplit reference group \(G/F\)
with an adjoint quotient and a maximal torus \(j:T\to G_V\) split by the
specified completion of \(E\). Only this local torus is given.

There is a global maximal torus \(i:S\to G\), an isomorphism \(a:S_V\simeq T\)
and a point \(g\) of \(G_V\) over \(V\) with
\(\operatorname{Int}(g)i_V=ja\). There are number fields \(K,L\) with
\(L=KE\), \(L/K\) Galois of degree \([E:F]\), and a full place \(Q\)
copying both completions of \(P\). Over \(K\) the adjoint quotient,
quasisplitness and maximality persist, and \(S_K\) splits over \(L\).

Fix any connected reductive marked local twist \(X\) at \(j\). Over the
completion \(W\) at \(Q\) there is a connected reductive marked twist \(Y\)
for the new reference group, together with an embedding of algebraic closures
and an isomorphism \(f:X.J_W\simeq Y.J\). If \(d\) identifies the new torus
with \(T_W\) by the tower comparison and \(a\), the new marking is
\(f X.k_W d\). The chart commutes with \(f\) after undoing conjugation by
\(g\) and applying the tower isomorphism on the reference group. An identity
twisting cocycle remains the identity.

## Global pair and copies

Take a chain \(T\xrightarrow{t} M\xrightarrow{m} P_1\xrightarrow{p} X.J\)
with composite \(X.k\), where \(P_1\) is parabolic, \(M\) is a rational
Levi, \(pm\) is not an isomorphism and every rational cocharacter of
\(T\) maps to the center of \(M\). The last condition is the cocharacter
test for ellipticity. The conclusion `GlobalizesMarkedLevi` applies to
**the maps** \(t_W d,m_W,f p_W\).

* Over \(K\) a cocharacter of \(S_K\) presents a reference parabolic
  and Levi and, at \(Q\), the indicated chain in \(Y.J\).
* After a further Galois base extension and corresponding compositum,
  again preserving the degree, there is a global adjoint twist \(H\) of
  the quasisplit reference group. It carries the marked torus, a parabolic
  and a Levi presented by the same cocharacter after base change. The torus
  splits over the compositum, where both \(H\) and the Levi have split
  maximal tori. Both global chains satisfy properness and the centrality test.
  `MatchesInnerLevi` gives the geometric comparison and the formula for
  its Galois discrepancy on the Levi.
* A set \(U\) of \(3[E:F]\ge 3\) finite places consists of full copies
  of \(Q\), with another full copy outside \(U\). At each place of \(U\),
  `MatchesMarkedLeviCopy` identifies the marked chain with the local one
  over the copied field and compares the charts up to conjugation by a
  geometric torus point. These comparisons use the intermediate model \(Y\).
  The group \(H\) is quasisplit at every remaining finite and infinite
  place. If the cocycle of \(Y\) is the identity, \(H\) is the reference
  group itself over the final base field and is globally quasisplit.

This is the marked case of the construction. It presupposes a global
quasisplit reference group, a full place and a marking of the local twist.
The global quasisplit conclusion uses an identity cocycle, so a quasisplit
input should be presented with that normalization. The statement does
not assert the existence of these initial choices or the preservation of
Assumption 5.2(1) in Lemma 7.2(i).
