# Comparing primitive modules through a bialgebra equivalence

`primitiveExpansion_bijective` treats the extension of a finite
commutative, cocommutative bialgebra \(A\) over a perfect field \(k\)
of characteristic \(p\) to a perfect extension \(K\). The target
bialgebra \(B\) is identified with \(K\otimes_k A\) by a specified
bialgebra equivalence. Suppose a power of \(p\) kills the primitive
module of \(A\). Then any \(W(K)\)-linear comparison from the extension
of this module to the primitives of \(B\) having the prescribed coordinate
formula on \(1\otimes x\) is bijective.

Transport the output through the inverse bialgebra equivalence, then
include the resulting primitives in the full covectors. The coordinate
formula gives the hypothesis of `primitiveExpansion_injective`. For
surjectivity, `mem_primitives_tensor_iff` supplies the extended primitive
equation and `coeff_zero_injective` detects zero on primitives by their
zeroth entry. Apply `primitiveExpansion_preimage` and cancel the
injective transport map.

This is an internal reduction for the comparison of primitive covectors
as in Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III,
§1.2, printed pp. 125–126 and §2.2, Proposition 2.2(i), pp. 134–135.
The latter gives the natural map for finite extensions.
