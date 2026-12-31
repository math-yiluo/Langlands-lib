# Induction coordinates on a multipliable unitary weight

In the adjoint representation used for the local factors of AGIKMS, Appendix A.6, a restricted weight can arise from several matrix entries. `WeightChain L β` specifies the case where the positions of weight β are exactly $(i,j)$ and $(j,k)$ and the position of weight $2β$ is exactly $(i,k)$. Index reversal exchanges the distinct endpoints and fixes the middle index.

For a unitary twisted parameter $\phi$, write $r(g)=\phi(g)_{ii}(\phi(g)^{-1})_{jj}$. Suppose the character of `χ : ComplexCharacterData` equals $r$ on the complex Weil subgroup. `WeightChain.planeEquivalence` identifies the representation induced from this character with the entire β constituent. `planePresentation` gives a single induced block for any continuous object with that underlying constituent. This includes the case of a conjugation-invariant character. The existence of the chain and the character are hypotheses.

The proof is an internal calculation with the pinned action and the function model of induction. The chain forces the restricted weights at $i$ and $j$ to occur at unique indices, so the relevant row and inverse column are diagonal and $r$ is nonzero. Reading the $(i,j)$ entry defines a functional $f$ that transforms by $r$ on the complex Weil subgroup. Under the other coset representative $J$, the pinned action gives

$$f(\rho(J)x)=-(-1)^{i+j}r(J)x_{jk}.$$

Support and the two matrix units make $(f(x),f(\rho(J)x))$ bijective onto $\mathbb C^2$. These are the two evaluation coordinates of $g\mapsto f(\rho(g)x)$, which intertwines the given action with right translation. Inverting this map after the induction equivalence yields the claimed orientation.
