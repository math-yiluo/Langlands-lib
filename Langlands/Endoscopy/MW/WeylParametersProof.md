# Proof of Weyl transport of Levi parameters

`weylParameters` proves [the transport statement](WeylParameters.md)
derived from Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.1.1, p. 3 and I.3.1, pp. 54–55. The underlying Levi
is connected reductive, so the [split-center existence theorem](SplitCenterProof.md)
provides the centers used here.

Fix a representative $g$ of a coset transporting $A=\widetilde M$ to
$B=\widetilde N$. By the [transporter criterion](LeviWeylProof.md),
conjugating the embedding of $M$ by $g$ gives the same subgroup functor
as the embedding of $N$. Comparing representations of this functor gives
an isomorphism $e:M\to N$ over conjugation by $g$.

A central map into $N$ is unchanged by conjugation by $N(F)$.
Consequently we can test its invariance under the twist at any rational
point of $B$. Indeed the [Levi chart](ParabolicProof.md) says that the
ratio of the two origins belongs to $N(F)$, so the two adjoint maps
differ by this inner automorphism. Now the origin $z$ of $A$ maps to
$gz\theta(g)^{-1}$ in $B$. The adjoint maps at those two points
intertwine under conjugation by $g$. This proves that the image by $e$
of the fixed split center $C$ of $A$ is central and fixed in $N$.

Factor through the fixed split center $D$ of $B$ by universality. The
factor for $g^{-1}$ is the inverse, as one checks after composing into
$G$ and cancelling the embeddings. Right multiplication of $g$ by any
element of $M(F)$ leaves the map unchanged by centrality. This gives
one torus isomorphism for the whole coset. Its value at a single
representative already determines it by cancellation.

The identity and product laws for these maps follow after composing
into $G$ and using the corresponding laws for conjugation. The product
of cosets is a Weyl coset by the rational multiplication law. On real
parameters the proof checks the identity and composition laws for
postcomposition on pure tensors, then uses linearity. Applying these
laws to the torus isomorphism and its inverse supplies the required
linear equivalence, which is prescribed uniquely by the torus map.
