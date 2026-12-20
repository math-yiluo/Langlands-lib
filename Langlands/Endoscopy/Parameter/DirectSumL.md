# Finite direct sums of L-representations

`Langlands.Endoscopy.Parameter.DirectSumLStatement` is a closure property of the definition `LRep` in `LocalGL`. It is useful when comparing two sums of parameters by their characters, for example in the virtual parameter calculation of AGIKMS, Lemma 7.1.1, pp. 119–120.

Fix either local kind and a group $W$ with a topology. For a family of L-representations $\phi_i$ of degrees $n_i$ indexed by $i\in\mathrm{Fin}(r)$, fix a bijection $e$ from the disjoint union of the sets $\mathrm{Fin}(n_i)$ to $\mathrm{Fin}(N)$. Then there exists an L-representation $\Phi$ of degree $N$ whose matrix on each element of the common Langlands source is the block diagonal of the matrices of the $\phi_i$, with both indices transported by $e$.

In particular, the block matrices give a homomorphism, have semisimple Weil action element by element, are continuous on $W$, and have polynomial entries on the Deligne factor in the sense of `AlgebraicL`. The statement allows the empty sum and zero-dimensional summands. This is a derived linear-algebra assertion and imposes no irreducibility, boundedness, or packet conditions.
