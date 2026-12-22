# The sign of the induced parameter in a diagram

On the symmetric orbits with nontrivial dual norm, take the product
of the two parameter sequences of `ParameterSequences`. The retraction
for `parameterNorms` preserves the value at each positive embedding.

For a coroot system $b$ and integer multiplicities $n_i$, `pullDual`
sends $v$ in degree one to the coordinates

$$
 (b_{i,j}^{\vee}(v)^{n_i})_{i,j},
$$

where $j$ runs through the embeddings of the root field. Opposite
embeddings give reciprocal values. The map is equivariant and kills
the differential by the corresponding identities for each dual coroot.

Suppose $z$ is a parameter cycle and the $n_i$ on these orbits are odd.
Evaluation at $z_2$ gives $-1$ in all coordinates. Indeed, evaluation
is independent of the embedding by the fixed point calculation in
`RootOrbitSign`. At the base embedding the value before exponentiation
is the dual norm, which is $-1$ by `dual_neg`.

`parameter_defect` compares this with the induced parameter built from
the signed representatives of Mœglin–Waldspurger I.2.2. At a positive
embedding $j$, the defect of the quotient section at `pullDual` is $1$
if $w^{-1}j$ is positive and $-1$ otherwise. The inverse of the norm of
the induced parameter has the same value by `WeilLift.parameter_sign`.
The two elements agree since both are indexed by unordered pairs.
