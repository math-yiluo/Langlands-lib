# Transpositions in the negative Jacquet word

`InitialTranspositionsStatement` gives a sufficient condition for the three maps of `ECR.NegativePacking.Transpositions` used by `InitialPacking.Models.exchange`. This is a derived step toward the standard module calculation of [AGIKMS, Lemma 7.2.2(2), pp. 122–124](https://arxiv.org/abs/2410.13504v3) used in §7.3. The negative word comes from the opposite induction. Packing it requires moving a completed segment past the next singleton and identifying the kernel when they join.

On an integral cuspidal twist line with origin $\rho$, write $B_z=[-z,0]$ and $P_i=[-i-1,-i-1]$. All products use the special heads of the segments. For a family $D(A,t)$ of smooth representations, where $A$ records packed endpoints and $t$ is the remaining word, `Models` assumes the following local realizations.

* Moving a leading $(0,z)$ into $A$ presents the two representations by products of the same multiset of blocks $B_a$ for $a$ in $A$ with one extra $z$.
* Moving $B_z$ across $P_i$ presents the two representations by the products for the lists $[B_z,P_i]$ and $[P_i,B_z]$.
* When $z=i$, the representation for the fused endpoint $i+1$ is presented by the single block $B_{i+1}$.

Each comparison uses a common outer functor to the smooth category of the ambient group, with specified equivariant isomorphisms. In the last case this functor must preserve short exact sequences. These are hypotheses on induction in stages, including the factors outside the displayed products. They may be chosen separately for each comparison. The statement does not construct the realizations.

The conclusion gives isomorphisms in the first two situations with $z\ne i$ in the second, and for $z=i$ a map from the first order to the second whose kernel is equivariantly isomorphic to the fused representation. The distinction follows from interval precedence. Only the adjacent intervals at $z=i$ lead to a linked pair.
