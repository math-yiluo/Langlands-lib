# Finite analytic sections

For the analytic comparison suggested by AGIKMS §4.3, pp. 84–86, an
algebraic complex vector space can be used as the fixed space for a
one-parameter family. `AnalyticSection` describes finite sums of functions
$z\mapsto c(z)v$ with $c$ analytic at zero and $v$ fixed. This definition
requires no topology on the vector space.

Any algebraic linear functional gives a continuous scalar function at zero
on such a section. If two sections agree on a punctured neighborhood of
zero, these scalar functions agree at zero as well. Separation by the
algebraic dual gives equality of the vectors there. Thus `germ_eq` detects
equality of germs on the punctured neighborhood, and multiplication by the
coordinate is injective.

For a scalar coefficient its divided difference at zero extends analytically
by the power series formula. Applying this to each summand of a section $f$
gives another finite analytic section $g$ with $f(z)-f(0)=z g(z)$. Hence the
kernel of evaluation on the germ space is the image of multiplication by
$z$. Constant sections give surjectivity. `AnalyticSection.fiber` bundles
these facts as a specialization.
