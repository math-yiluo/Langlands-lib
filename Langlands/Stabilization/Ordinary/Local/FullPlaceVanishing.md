# Vanishing from three identified completions

This is a sufficient condition for the vanishing in Arthur, *A stable
trace formula III*, §8, Lemma 8.1, pp. 118–123. In place of the duality
argument around (8.7), it uses norms of idèle tensors and compares the
images of one local fundamental class at three places. The notation for
points is additive, so inversion becomes negation.

Let $E/F$ be Galois with group $G$. Take three places $P,Q,U$ of $F$ with
unique extensions to $E$, pairwise distinct upstairs, and compatible
identifications from $P$ to $Q$ and $U$ as in `FullPlace.Matches`. Assume
relative local class formations and a locally compatible family of global
classes. The common multiplicative module is $M$. The module $D$, free over
the lifted integers, plays the role of the cocharacter lattice. Choose an
additive identification $t:(M\otimes D)^G\simeq T$ with a topological
abelian group. `readAt` applies the actual idèle projection on the first
tensor factor, then $t$. `readThree` combines the three such maps with
an additive map $b$ to a topological abelian group $R$ for all other
coordinates. Write $L$ for this combined map.

The finite sets $V$ downstairs and $S$ upstairs specify the approximation
condition `TorusNorm.away`. For each of the three places, `Retained`
requires membership upstairs in $S$, continuity in the local unit variable
of the norm of each pure tensor in the chosen coordinates (`localNorm`),
and vanishing of $b$ on tensors inserted there. On norms of pure tensors
with fixed second factor, $b$ is continuous in the idèle variable and
vanishes for idèles satisfying `away`.

Let $A\subset T$ be open, dense and closed under negation. Let $B\subset R$
be open and contain the $b$-image of some adelic tensor norm. Suppose
$e:T\to\mathbb C$ and $k:R\to\mathbb C$ are continuous on $A$ and $B$
respectively, $e$ is odd on $A$, and

$$e(x)+e(y)+e(z)+k(r)=0$$

whenever $(x,y,z,r)\in A^3\times B$ is the $L$-image of an invariant
principal tensor. Then `FullPlaceVanishingStatement` says that $e$ vanishes
on $A$. Applying this criterion to a specific torus still requires the
field identifications, the realization of the remaining coordinates and
the stated regularity and norm hypotheses.
