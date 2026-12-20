# Local centralizer coordinates for the translated weight

Let $x$ be the diagonal matrix of an ordered regular split pair. At a place $v$ in the notation of `KTheory.NumberFieldPlace`, write $x_v$ for its base change to the completion. Then `localOrbitWeight` is a continuous real function on
$$Z(x_v)\backslash \mathrm{GL}_2(F_v).$$
The corresponding `linearOrbitWeight` lives on the quotient of the determinant norm-one group by the centralizer of the rational image of $x$. On representatives it agrees with `placeSplitOrbitWeight` at the same place, with the summands of the place type interchanged to account for the two indexing conventions.

The function `matrixOrbitWeight` evaluates the place contribution on an adelic conjugator followed by the fixed norm-one translation. This depends only on `kpAdelicGLEval` of that conjugator. Indeed, naturality of the matrix description of group scheme points identifies the local point with the matrix of projected entries. The finite and infinite completions used for matrix evaluation give those same entries, using the canonical comparison of completions at finite places.

To define the local function, insert the matrix with identity components elsewhere. The insertion of an element centralizing $x_v$ commutes with the adelic image of $x$, as one checks componentwise. Any such adelic matrix is diagonal since the difference of the distinct rational eigenvalues maps to a unit of the adele ring. Hence left diagonal invariance gives descent. The same argument applies to the positive scalar coordinate of `kpTraceNormSplit`, which commutes with the norm-one factor.

Thus `linearOrbitWeight_normSplit` identifies the weight of the norm-one part of any adelic conjugator $g$ with the local weight of the class of its original component $g_v$. This is the form used in the product description of ordinary and projected covering orbital integrals.
