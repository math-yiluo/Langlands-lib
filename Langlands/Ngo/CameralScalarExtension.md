# Changing the coefficient field of cameral groups

The groups in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.4, pp. 33–37, are described by equivariant maps to a torus and a
condition at points fixed by root reflections. This module compares
the corresponding functors over a field extension \(K/k\).

For finite reduced data with finite free lattices and good characteristic
for the given base, `Cameral.scalarFixed` and `Cameral.scalarRoot`
give natural isomorphisms
\[
  \operatorname{fixed}_k|_{R_K}\simeq\operatorname{fixed}_K,
  \qquad
  \operatorname{rootFunctor}_k|_{R_K}\simeq\operatorname{rootFunctor}_K.
\]
Here \(R_K\) is the algebra of Weyl invariants over \(K\), and the
left sides evaluate the original functors by restricting each test
along the coefficient map \(R_k\to R_K\). `scalarRoot_inclusion`
identifies the two inclusions of the root subgroups into the fixed
point groups.

## Proof

`CoverHom` is a Weyl-equivariant ring map between the two cameral
cover rings. Postcomposing a character-valued point with the induced
map on units preserves equivariance. For the root condition, compose
a geometric point of the new cover with the ring map. If a reflection
fixes the new point, it fixes the composite by equivariance. The
root value at that composite is exactly the value at the new point
after postcomposition, hence is one. This works for a map of rings
without any bijectivity assumption.

For a bijection, the inverse ring map commutes with the action by
injectivity of the original map. It therefore induces inverses on
both groups. Apply this to `scalarCover` using `scalarCover_bijective`.
Naturality follows on each character by `scalarCover_natural`.

For a root subdatum in good characteristic for both bases,
`scalarFixed_transfer` and `scalarRoot_transfer` express compatibility
with the homomorphisms of §2.5.1, pp. 37–38, in the split models.
The two composites agree on each character by `scalarCover_transfer`.
