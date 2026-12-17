# Comparing the tensor and internal Hom constructions

`Langlands.Geometry.Perverse.weilTensorComparison` proves
[WeilTensorStatement](WeilTensor.md). All comparisons are made before
forgetting the Weil structures.

The symmetry comes from the native symmetric monoidal structure on the
ambient derived category. The functor of tensoring on the right by
$K\otimes^L M$ is isomorphic by associativity to the composite of
tensoring first by $K$ and then by $M$. Uniqueness of right adjoints and
the native internal Hom comparison therefore give
$$
 R\mathcal Hom(K\otimes^L M,N)
 \simeq R\mathcal Hom(K,R\mathcal Hom(M,N)).
$$
Taking $N$ to be the dualizing complex gives the duality formula.
For fixed $M$, the functor $K\mapsto D R\mathcal Hom(K,D M)$ is
triangulated by exactness of the two contravariant functors, restricted
to constructible complexes. The formula and biduality identify its
values with $K\otimes^L M$.

Write $[A,B]$ for sheaf internal Hom. If $F$ is lisse, the sheaf
comparison `ihomFunctorIsoIhomFunctorCompIhomFunctor` with the tensor
unit in its middle argument gives
$$
 [[F^\vee,G],-]\simeq [F,[G,-]].
$$
Since $[F,-]$ is exact, deriving the right side amounts to applying it
after the right derived functor of $[G,-]$. The native internal Hom
out of a sheaf in degree zero computes the corresponding right derived
functor. Thus tensoring by $[F^\vee,G][0]$ and successively by $F[0]$
and $G[0]$ have isomorphic right adjoints. Comparing the left adjoints
at the tensor unit gives the required isomorphism for sheaves.
