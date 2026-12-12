# Opposite quarter turns and the selected real Weyl lift

Let $b$ lift the inverse adjacent permutation matrix and let $k$ lift the positive quarter turn. The quotient $d=k^{-1}b$ projects to a diagonal sign. The diagonal norm of its projection is one in each coordinate, since it is positive and its square is one. Hence left translation by $d$ preserves every Borel Iwasawa height. Conjugation of the canonical upper splitting gives $b x(t)=k x(-t)d$ for the lifted simple root $x$.

`kpRealSelectedQuarterTurn` transports given scalar continuations for $k$ and $k^{-1}$ to the selected coordinates for $b$ and $b^{-1}$. In the forward integral use `kpRealSelectedLocalIntegral` followed by negation on the real line. The forward output is evaluated at $d$ times the local argument. In the reverse integral the height untwisting passes through $d$ and the translated argument contains $db^{-1}=k^{-1}$. This leaves the reverse output at the original argument.

`IsKPSelectedLocalContinuation.pullback` justifies both changes of variables by transporting measurability, integrability and the cleared integral identity along a measure-preserving measurable equivalence. Holomorphy is pointwise in the evaluation argument. These comparisons require the two scalar continuation hypotheses and are independent of their construction.
