# Common weight vectors from an adjoint pairing

`VoganLieResolution.AdjointPairing` packages a sesquilinear form $B$ on a representation $V$ of a complex Lie algebra $H$. It requires $B(v,v)\ne 0$ whenever $v\ne 0$ and, for every $t\in H$, some $s\in H$ satisfying $B(tv,w)=B(v,sw)$ for all $v,w$. These internal hypotheses are convenient for the trace pairing on a compact Cartan representation and pass to invariant subspaces.

When $H$ is abelian and $V$ is finite dimensional, `AdjointPairing.exists_basis` supplies a simultaneous weight basis. The left orthogonal of the weight vectors is an invariant subspace by the adjoint property. If nonzero, it contains a nonzero weight vector by Lie's theorem. This contradicts the diagonal condition.

Write $W$ for the span of the weight vectors. Pairing against a basis of $W$ gives a linear map into a coordinate space of dimension $\dim W$. Its kernel is zero by the orthogonality result, since the second argument is conjugate-linear. Thus $W=V$. Extracting a basis from the spanning set gives the desired eigenvectors and weights.
