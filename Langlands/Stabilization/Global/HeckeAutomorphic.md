# Automorphic Hecke classes for triplets

Arthur, *The endoscopic classification of representations*, §1.3, pp. 20–21, takes the families $c^S(\pi)$ of automorphic representations and then identifies families that agree almost everywhere. Section 3.3, pp. 138–139, imposes central compatibility and the condition for a triplet. `HeckeSpectrum.CAutAt` and `HeckeSpectrum.CAut` implement these two levels of labeling in the algebraic model of automorphic representations.

## Irreducible subquotients

`AutomorphicModel D` supplies the hypotheses for `adelicAutomorphicSubrepresentation` in `Langlands.Automorphic.GroupSchemeForms`. Its forms are smooth with a finite level on the rational quotient, finite under the maximal compact at infinity and the enveloping centre, and of moderate growth for a closed matrix embedding. The differential commutator hypothesis is the one used to form the actual enveloping action.

`IsConstituent V W` describes an irreducible subquotient $V/W$ on the compact-finite vectors. The upper subspace consists of automorphic forms. Both subspaces are invariant under the finite adelic group, the maximal compact at infinity and the complex enveloping algebra at infinity. Strict inclusion makes the quotient nonzero. Requiring every invariant intermediate subspace to be an endpoint expresses irreducibility. This formulation in the ambient space of smooth functions avoids any choice of representatives of a quotient vector.

## Reading the local characters

`Family.OccursIn` requires a nonzero vector of $V/W$ fixed by the product of the distinguished compact subgroups outside $S$. For each $v\notin S$, each vector $f$ in $V$ fixed modulo $W$ by $K_v$, and a transversal $T$ for $K_v g K_v/K_v$, it requires
$$
\sum_{x\in T} R(x)f - \widehat{1_{K_v g K_v}}(c_v)f \in W.
$$
Here the local action is by right translation after inserting $x$ at $v$ alone. This is the local spherical character convention of the trace formula on an algebraic subquotient. In particular, the scalar condition cannot hold only by absence of spherical vectors. `Family.Automorphic` asks for one constituent realizing the entire family.

`CAutAt` retains the families satisfying `Family.Compatible` and `Family.Twisted` from `Langlands.Stabilization.Global.HeckeClass` as well as automorphic occurrence. The central condition is Arthur's extension test on the family, separate from the choice of constituent. The twist condition is imposed almost everywhere. `CAut` takes the images of all these families under `Family.toClass`. This definition does not identify the constituents with summands of a particular trace formula. That identification requires the spectral and unramified inputs of the trace formula.
