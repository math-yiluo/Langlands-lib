# Vanishing on the regular set of invariant tensors

`RegularPlaceVanishingStatement` is a tensor version of the argument in
Arthur, *A stable trace formula III*, §8, Lemma 8.1, pp. 118–124. It uses
idèle norms to compare three places. The regular set is defined by
characters and the boundedness condition in (8.2) by a tuple of
valuations.

Let $E/F$ be a Galois extension of number fields with group $G$.
Take integral $G$-modules $M,D$, with $D$ free,
and three finite places $P,Q,U$ with pairwise distinct unique extensions
to $E$. Each place comes with coordinates identifying the local
multiplicative group upstairs with $M$. Require `FullPlace.Matches` from
$P$ to $Q$ and $U$, including compatibility of these identifications
with the field squares and decomposition maps. Use additive coordinates
$t:(M\otimes D)^G\simeq T$ in a topological abelian group.

Write $p,q,u$ for the maps `readAt` from $(J_E\otimes D)^G$ to $T$ at
these places. Let $b$ be an additive map from this same group into a
topological abelian group $R$ for the remaining coordinates. Take finite
sets $V,S$ of finite places of $F,E$ with $S$ lying over $V$. Assume that

* `Retained` holds for each place. Its extension belongs to $S$, the local
  norm maps on individual cocharacters are continuous and $b$ kills
  insertions of invariant tensors there.
* On norms of pure tensors with fixed second factor, $b$ is continuous
  in the idèle and vanishes when the idèle is one at infinity and on $S$.

Take finitely many nonzero integral linear forms on $D$ whose characters
on $T$, computed with the coordinates at $P$, are continuous. Let $A$
be the common complement of their kernels. Take $B\subset R$ open such
that $b(x)\in B$ for every principal invariant tensor $x$ with $p(x)\in A$.
In the torus application this condition expresses that regularity of a
rational point at one place implies regularity at the others.

For complex functions $e,k$ continuous on $A,B$ respectively, suppose
$e(a)+e(-a)=0$ on $A$ and

$$e(p(x))+e(q(x))+e(u(x))+k(b(x))=0$$

for principal invariant tensors $x$ with $p(x),q(x),u(x)\in A$ and
zero cocharacter-valued valuations at every place over a place outside
$V$ which does not split completely. Then $e$ vanishes on $A$.

Local class formation and the global fundamental class theorem supply
the compatible cohomology classes for comparing insertions.
The character test supplies a regular local norm. Approximation at $P$
and truncation away from the retained coordinates give an adelic norm
with remaining coordinates in $B$ and zero outside valuation tuple.
The three-place argument can then retain the whole tuple as a discrete
coordinate. This statement leaves the identification of a given torus,
its roots and its local functions with the specified data to applications.
