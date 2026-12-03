# Survival of the opposite cell in quotients of induction

For closed \(P\) with compact parabolic quotient, the actual induced functions are spanned
by translates of compact open cell sections. At a smaller level a section
with the same value at the identity has compact average equal to a
nonzero scalar times the original section. To see the scalar, evaluate the
average at the identity. Each value for a compact translate is either
zero or the specified vector, and the identity translate contributes the
specified vector. Covariance and compact invariance determine the result on
the whole cell. This gives a cell with nonzero image under any nonzero map
from induction, at a level chosen to have opposite factorization.

Use the continuous Levi projection, regular Haar measure on \(U\), cofinal
factored levels and opposite modulus balance of `OppositeCellClasses`.
For each compact subset \(C\subseteq U\), open level \(K\) and inducing
vector \(t\), assume there is one element of \(P\) that normalizes \(U\),
conjugates \(C\) into \(K\) and acts on \(t\) by a nonzero scalar under the
normalized inducing action. Apply this assumption to the finite set of
radical elements in a hypothetical zero relation together with \(K\cap U\).
Compression shows that the chosen nonzero image survives in the opposite
coinvariants. Composing the volume-normalized cell map with the map on
Jacquet modules gives a nonzero Levi intertwiner.

The induced cell sections and finite coset relation come from
`Langlands.Representation.Aubert.General.SecondAdjointnessCell`.
The averaging of finitely many Jacquet relations comes from
`Langlands.Representation.Jacquet.StablePairingAsymptotics`. The second
adjunction provides the context for the quotient calculation. See
`renard-2026-representations-groupes-reductifs-padiques`, VI.9.6,
equation (VI.9.6.1), French edition dated 9 July 2026, printed pp. 201–205.
