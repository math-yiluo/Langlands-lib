# Recovering norm twists from scalar height equations

`heightTranslateSpan f` is the complex algebraic span of $x\mapsto f(x-y)$ as $y$ varies. It is stable under taking differences with scalar multiples of translates.

Suppose $f$ is a nonzero continuous function on a real normed space, $Y_j$ are fixed directions indexed by a finite set of size $n$, and for almost every finite place $v$ there is a system `IsHeightHeckeSolution` for $f$ with displacements $(\log q_v)Y_j$ and target spectrum of size $n$. Then `exists_height_normPower_twist` gives a nonzero continuous $g$ in `heightTranslateSpan f` and complex numbers $s_j$ equal on equal directions, such that
\[
 g(x+tY_j)=\exp(-s_j t)g(x).
\]
For every such equation system on $f$, the target spectrum equals the multiset of the weights $u_j$ multiplied by the uniformizer values of the norm powers $|\cdot|^{s_j}$. This includes every multiplicity. The sign follows from `NormPowerTwist.finiteUniformizerValue_normPower`, since the value at a uniformizer is $\exp(-s_j\log q_v)$.

The proof uses `exists_irrational_heightLogSteps` and `exists_simultaneous_height_exponents` with a property requiring continuity, membership in the translate span, and preservation of every system satisfied by $f$. All three conditions are stable under the subtraction operation. Choose one exponent for each direction occurring in the tuple.

For the multiplicities, `IsHeightHeckeSolution.spectrum_eq` evaluates the equations at a point where $g$ is nonzero. Translation by a sum of displacements contributes the product of the multipliers. Cancelling $g(x)$ gives equality of the elementary symmetric coefficients with those of the weighted tuple. Expanding the Euler polynomial over subsets identifies the coefficients, and `Eigenvalues.eulerPolynomial_injective` gives the multiset equality.
