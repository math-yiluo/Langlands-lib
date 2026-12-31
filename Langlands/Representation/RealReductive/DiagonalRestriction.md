# Diagonal restriction of a Cartan parameter

For `DiagonalCartan` coordinates `P`, `P.restrictWeight Λ` is the pullback of
$\Lambda$ by $x\mapsto P.T^{-1}(x,x)$. It is the weight used to compare a
central parameter to the compact highest weights of a complex group. This is
an internal construction from the diagonal inclusion in `DiagonalParameter`.

At any $x$ with $\operatorname{Re}\Lambda(x,-x)=0$ in these coordinates, the
two factor evaluations have equal real parts. Adding them shows that each is
half the real part of the diagonal evaluation. When the smaller algebra is the
complexified compact Lie algebra of a real reductive group and the split
Cartan is stable under compact conjugation, it suffices for this hypothesis
to hold on elements negated by compact conjugation to obtain the two half
values at every normalized coroot. This uses `compactConj_coroot` from
`CompactCorootConj`.
