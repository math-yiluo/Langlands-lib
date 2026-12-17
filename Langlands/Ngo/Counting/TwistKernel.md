# The Galois kernel of a torsion twist

`Langlands.Ngo.Counting.TwistKernelStatement` isolates the passage in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.6 (p. 144), from an ambient Frobenius coboundary to the neutral class in Galois cohomology. It uses §§1.5.1 and 8.2.4 (pp. 14 and 143) for the two cohomology descriptions.

Let $\Gamma$ act compatibly on a group $B$ and a $B$-set $X$, with locally constant orbit maps on $B$. Fix $x\in X^\Gamma$, an equivariant identification $\iota:B_x\simeq A$ with a commutative group, a subgroup $I$ and a lift $F$ as in `IsFrobeniusLift`.

The comparison uses the following maps.

* $J:B^I\to G$ carries the action of $F$ to $\sigma$ and its image contains every periodic point of $\sigma$.
* $i:T\hookrightarrow G$ and $\varphi:T\twoheadrightarrow P$ respect the automorphisms $\rho,\sigma,s$ of $T,G,P$. Both $T$ and $P$ are commutative. Every point of $P$ is periodic and every positive power of $\rho$ satisfies the Lang equation on $\ker\varphi$.
* Given $j:A^I\to T$, assume that $J(u)=i(t)$ implies $u\in B_x$ and $j(\iota(u))=t$, where $u$ is viewed in the stabilizer and its image in $A^I$.
* $e:H^1(\Gamma,A)\simeq (P/(1-s)P)_{\rm tors}$ satisfies `IsFrobeniusComparison` for $j,s,\varphi$. Here $H^1$ uses locally constant cocycles.

Suppose $g^{-1}\sigma(g)=i(z)$ and the class of $\varphi(z)$ is torsion. Then there is $u\in B^I$ with $J(u)=g\,i(d)$ for some $d\in\ker\varphi$ and with $ux$ rational. Its invariant $c$ maps to the neutral class in $H^1(\Gamma,B)$ and satisfies
\[
 e(\iota_*c)=[\varphi(z)].
\]

The periodicity criterion supplies the correction $d$. The corrected Frobenius coboundary then lies in the image of the stabilizer, which gives rationality by density. For a twisted object the ambient coboundary and the torsion condition are the separate inputs described by `TwistPartitionStatement` and `TwistedClassStatement`.
