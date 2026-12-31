# Parseval on the compact part of a split torus

For a second countable compact Hausdorff abelian group $G$ with Haar
probability measure, `splitCompactCoeff` takes the coefficient of a test
$f$ against a circle character $\chi$ by integrating $f\overline{\chi}$.
The intended compact group is the degree-zero part of the rational split
torus quotient. No arithmetic description of its characters is needed.

`countable_compactDual` uses the embedding in the space of continuous maps
and discreteness of the dual. The orthogonality of the characters follows
from the zero integral of each nontrivial character. For completeness,
`CompactExtension.separates` separates points by characters and
`CompactCharacterCompleteness.span_topologicalClosure_eq_top` gives density
in continuous functions by Stone–Weierstrass. The continuous map into
$L^2$ has dense range, so the characters give a Hilbert basis.

`hasSum_splitCompactCoeff` applies the inner product expansion in this basis
to continuous functions $f,g$. It sums the coefficient of $f$ times the
conjugate coefficient of $g$ to $\int f\overline g$. Taking $g=f$ gives
the squared norm formula. Finally Haar invariance shows that replacing
$f(x)$ by $f(ax)$ multiplies its coefficient by $\chi(a)$.
