# Exterior support of a simple head

Let $q:X\to J$ be a `RealSegmentHeadMap`. It is a surjective intertwiner whose kernel contains every proper invariant subspace of $X$. Let $p$ be a nonzero functional on $X$, with diagonal eigenvalues $\lambda+\rho$, killing the actions of strictly upper triangular matrix units. There is no assumption that $p$ factors through $q$.

`RealDualExteriorHead` bounds every parameter in `DualExteriorSupport` on $J$ in degree $r$ with trace twist $c$. As a multiset it equals the entries of $\lambda+c$ with one subtracted at each of $r$ distinct indices. If $p$ kills a lower matrix unit $E_{ij}$ as well, the indices can be chosen so that selecting $i$ forces selection of $j$, simultaneously for all such units.

The main step is `head_tensorAdjunction_surjective`. For a finite pair module $F$, let a central element $z$ act nontrivially on $J\otimes F$. Its action on $X\otimes F$ is an intertwiner by `realPair_center_compact` and centrality in the enveloping algebra. By `pairModuleTensorAdjunction`, contracting this operator against the dual of $F$ gives an intertwiner
$$
A:(X\otimes F)\otimes F^*\longrightarrow X.
$$
If $qA$ vanished, evaluation against every dual vector would kill the action of $z$ after applying $q\otimes 1$. The equivalence `tensorDualEvaluationEquiv` and surjectivity of $q\otimes 1$ would then force the action on $J\otimes F$ to vanish. Thus the range of $A$ is invariant and escapes the kernel of $q$, so it is all of $X$.

For the shifted dual exterior power, each central element with value one at a supported character acts nontrivially on the head tensor. Since $A$ is onto, $pA$ is nonzero. Evaluating on pure tensors and identifying the exterior space with its double dual gives the detection hypothesis of `realDualExteriorWeights`. The character conclusion there becomes multiset equality by `realPairedNormalizedCharacter_eq_iff`.
