# The incoming differential on one face

`Langlands.Aubert.General.RationalPointFamily.RationalFaceCancellationStatement`
uses the signed complex $A$ of `General.RationalTerminalExpansion` on
rational points. Given a finite-length object $X$ of support rank $t<r$,
put $m=r-(t+1)$ and $Y=A.\mathrm{quotient}(m+1)(X)$. Let $h$ satisfy
`HasBalancedCellWeights` of `General.RationalCellWeights`. Let $\rho$ be a
nowhere zero orientation factor equal to one on coatoms and satisfying the
edge identity in `General.OppositionFaceSign` for inner labels in the
universe of the simple relative roots.

For any $f:A^{m+1}(Y)\to X$ satisfying `IsTerminalExpansion` with weights
$\rho(I)h(I)$, the assertion requires for every removed subset $s$ of
size $m$ that

$$
f\circ\partial^m_Y\circ\iota_{s,Y}=0.
$$

The formulation comes from `SignedDegrees.inc_diff` in `General.FaceMap`.
Its sum runs over the roots in the complement $K$ of $s$. Removing one
more root corresponds to a maximal proper standard Levi inside the Levi
at $K$. This explains the use of the orientation of a singleton face in
the edge identity. The vanishing requested is for the signed sum over
those refinements.
