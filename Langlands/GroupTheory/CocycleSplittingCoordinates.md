# Coefficient tensors inside the splitting module

Let $c$ be a normalized two-cocycle of a finite group $G$ with coefficients
in an abelian group $A$. Write $S=A\oplus I$ for the underlying integral
module of the [splitting representation](CocycleSplittingExtension.md).
For an integral representation $D$ put $U=A\otimes D$ and $V=S\otimes D$,
both with the diagonal action. This calculation derives the sequence
$$
  0\longrightarrow U^G\xrightarrow{i} V^G\xrightarrow{\partial} D
$$
exact at $U^G$ and $V^G$ directly from the splitting coordinates.

`includeTensor` is equivariant by the action formula and has left inverse
`firstTensor` on the underlying modules. It restricts to `includeFixed`,
the map $i$. For $g\in G$, `coordinateTensor` is the map
$C_g((a,v)\otimes d)=v(g)d$, and `boundary` is the restriction of $C_1$
to invariants. These coordinates vanish on `includeTensor`.
By right translation, $C_1(gx)=g C_g(x)$. Thus an invariant killed by
$C_1$ has every $C_g$ zero. With $u$ the
[universal crossed homomorphism](CocycleSplittingUniversal.md),
`tensor_expansion` expands the identity on $V$ by applying `symbol_expansion`
on pure tensors. The difference between $x$ and the inclusion of its first
coordinate is
$$
 \sum_{g\in G} u(1,g^{-1})\otimes C_g(x).
$$
Hence an invariant in the kernel is the inclusion of its first coordinate,
which is itself invariant by injectivity and equivariance. This proves
`exists_includeFixed`.

For the [norm symbol](CocycleSplittingPairing.md) $p(x,d)$,
`boundary_normSymbol` gives $\partial p(x,d)=\bar x^{-1}d-d$.
Indeed summing over all translates of $u(x)\otimes d$ picks out the terms
indexed by $\bar x^{-1}$ and $1$ with opposite signs, since the augmentation
coordinate of $u(x)$ is $\delta_{\bar x^{-1}}-\delta_1$.
