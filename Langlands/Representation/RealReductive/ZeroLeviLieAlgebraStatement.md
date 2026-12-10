# The Lie algebra of the zero Levi subgroup

In the Langlands decomposition \(MAN\), the Lie algebra \(\mathfrak m\) of
\(M\) is the complement of \(\mathfrak a\) in
\(\mathfrak z_{\mathfrak g}(\mathfrak a)\) orthogonal for the positive trace
form. Knapp, *Representation Theory of Semisimple Groups* (1986),
Chapter V, §5, p. 133, gives the orthogonality and centralizer identities
in properties (i) and (v), and identifies \(\mathfrak m\) as the Lie algebra
of \(M_0\) in (5.7).

`ZeroLeviLieAlgebraStatement` expresses this identity for a parabolic pair in
the ambient real associative algebra. On the left, the Lie algebra is taken
from `P.zeroLevi`, the real reductive realization of `P.zeroLeviSubgroup`.
On the right, `P.zeroLeviLieAlgebra` is the subalgebra of \(\mathfrak g\)
defined by commuting with the split part and being trace-orthogonal to it.
The trace is that of the left regular realization. On a split vector \(H\),
the equality \(H^\dagger=H\) identifies this orthogonality with that for the
positive trace form.
