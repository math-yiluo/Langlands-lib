# Tangents to a Weil restriction of a norm-one group

Let $E/k$ be a finite extension and $A$ a central simple $E$-algebra with
compatible $k$-structure. Write $G$ for the Weil restriction of its reduced
norm-one group. `Langlands.GroupScheme.WeilNormOneLieStatement` asserts that
$\operatorname{Lie}(G)$ is linearly isomorphic over $k$ to the reduced-trace
kernel $T$ of $A$. The bracket corresponds to the commutator in $A$.

Write $i$ for the resulting linear map into $A$. For every field extension
$L/k$ and $z\in L\otimes_k\operatorname{Lie}(G)$, take the point over the dual
numbers of $L$ given by `Lie.kernelScalarExtension`. In the coordinates
`weilNormOneTensor` its underlying tensor is
\[
  1+\varepsilon (1\otimes i)(z),
\]
where the tensor on the right is first mapped along the inclusion of $L$ into
its dual numbers.

This is an internal comparison for transferring invariant forms. Its origin is
the tangent formula for the norm-one group in `NormOneLieStatement`, combined
with the dual-number description of Weil evaluation. Including arbitrary
scalar extensions lets one compare the linear map with an isomorphism of
group functors defined only over an extension field.
