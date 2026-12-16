# The scheme torsor description of a quotient fibre

For a group scheme \(G/S\) acting on the left on \(Z/S\),
`FppfTorsor.QuotientObject G Z` consists of a scheme torsor \(P\)
and an equivariant map \(a:P\to Z\). An arrow to \((P',a')\) is
an equivariant isomorphism \(e:P\to P'\) such that \(a'e=a\).
These form a groupoid by composition of the torsor arrows, since the
inverse isomorphism satisfies the reversed compatibility equation.

`forget` is faithful. Postcomposition by an equivariant \(b:Z\to Y\)
defines a faithful functor of quotient fibres. If \(b\) is a monomorphism,
this functor is full as well, since \(ba'e=ba\) implies \(a'e=a\).

Given a section \(s\) of \(P\), `EquivariantMap.pointEquiv` identifies
equivariant maps \(P\to Z\) with sections of \(Z\) by evaluation at
\(s\). For a point \(x\) of \(P\) over a test scheme \(T\), there is
a unique \(d(x)\) with \(d(x)s_T=x\). Equivariance forces the value
of \(a\) at \(x\) to be \(d(x)a(s)_T\). Conversely, evaluate the
difference morphism at the universal point of \(P\) and let it act on
any given section of \(Z\). This defines the required morphism because
\(d(gx)=g d(x)\) and \(d(s)=1\).

This is the internal construction of the quotient groupoid for
`FppfTorsor` and its left action convention. Its objects assume scheme
representability. This construction alone makes no assertion that all
fppf sheaf torsors for an arbitrary group scheme are representable.
