# Invariant tensors for the differential of a fixed Weil comparison

This is the linear algebra behind the Lie calculation in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.8, printed pp. 48–49.
Let \(X\) be the finite free character lattice of the root datum,
\(K\) a field, \(R\) a \(K\)-algebra, and \(B\) an \(R\)-algebra on
which the Weyl group acts by \(R\)-algebra maps. Use compatible
\(K\)-algebra structures. Write
\(\mathfrak t=(K\otimes_{\mathbb Z} X)^\vee\).

`tensorCharacters` identifies \(B\otimes_K\mathfrak t\) with additive
functions \(X\to B\). It sends \(b\otimes l\) to
\(x\mapsto l(1\otimes x)b\). The proof uses finite free duality and
the universal property of extension of scalars, then checks
\(R\)-linearity on pure tensors. Evaluating the transformed tensor at
\(wx\) gives the transform of the original value at \(x\). This uses
the contragredient action on the dual. Hence `tangentTensors` identifies
diagonal invariants with equivariant additive functions. The calculation
on pure tensors also proves compatibility with an equivariant map
\(B\to C\).

For an affine group scheme equipped with a comparison to the fixed
Weil functor satisfying `FixedWeil.TangentComparison`, `lieTensors`
composes the differential on characters with the inverse identification.
Suppose two such groups are related by a morphism whose effect on
dual-number points agrees, under their comparisons, with the equivariant
map of algebras. Then `lieTensors_map` gives a commutative square with
the induced map on invariant tensors. The vertical equivalences thus
identify the images of the horizontal maps. `lieTensorCokernel` uses
the resulting equivalence of quotients to compute the Lie cokernel as
the cokernel on invariant tensors.
