# Restriction to one adelic character norm

For an algebraic character \(\chi\) of a group scheme \(H\) over a
number field, `characterNormOne` is the kernel on adelic points of the
normalized absolute value of \(\chi\). The kernel is closed by continuity,
and the product formula puts the diagonal rational points in this kernel.
`rationalCharacterNormOneSubgroup` is their image.

For \(f:G\to H\), `mapCharacterNormOne` is the continuous adelic map
from the kernel for \(f^*\chi\) to the kernel for \(\chi\).
The character norm commutes with pullback, so the source kernel is the full
preimage of the target kernel. `isOpenMap_mapCharacterNormOne` applies
openness under restriction to a full preimage. This needs only openness
of the full adelic map.

Suppose every \(y\in H(\mathbb A_F)\) admits \(b\in G(\mathbb A_F)\)
with \(y f(b)^{-1}\in H(F)\). If \(y\) has \(\chi\)-norm one,
the product formula forces \(f(b)\) to have \(\chi\)-norm one as well.
`exists_mul_mapCharacterNormOne_inv_mem_rationalSubgroup` uses this
identity to pass the same rational coset coverage to the restricted map.
