# The positive constant term on connected tests

Fix a matrix chart `C` for a proper induction on a nonarchimedean ambient group, transfers `D` and a residual representative $s$. Assume second countability for the GL block groups. Use the positive factors for the padded and residual representatives in this order, with groups $L$ and $H$ as given by the points of their factor parameters. Let $X$ be the GL product of the induction. `PositiveParabolic` assumes that $L$ is nonarchimedean and gives a parabolic model on $L$ with coordinates on $X\times H$, measure `C.dg` times the specified Haar measure of $H$, and the `Coordinates.Components` laws.

For the constant term calculation assume also that $L$ is second countable. Denote the normalized ordinary constant term in these coordinates by $K$. For a connected test $h$ on $L$, `expansion` samples $K(h)$ on the GL variable using `Coordinates.slices`. The component laws imply that the identity component is normal, contains the radical and cuts out the identity component of $H$ on the Levi. By `slices_component` each sample vanishes outside that component of $H$. Thus the residual tests are connected. `expands` lifts `slices_expand` to equality of Schwartz–Bruhat tests

$$ K(h)=\sum_j u_j\otimes v_j $$

with $u_j$ obtained in the GL chart and $v_j$ the sampled connected tests. `factors` uses this expansion for the positive constant term of `PrincipalFactors`, given the two twist equalities, the positive even orthogonal implication, the common negative key and the three first character relations. Below $F$ is any such system of principal factors with `F.ct` equal to `expansion`.

Let $W$ multiply GL tests by the upper positive character pulled back through the determinant. `weightTest` gives this linear map. `positiveChar_eq` identifies the positive twisted character with $\Theta\circ W$ for the inducing character $\Theta$ by `positive_weight` and surjectivity of the GL test chart. Write $d$ for the positive sheet index viewed in $\mathbb C$. For an upper pair $(h,k)$, `send` identifies the positive test of `F.send` with

$$ d^{-1}\,((\Theta\circ W)\otimes 1) K(h), $$

where the tensor with the identity denotes partial evaluation. The proof applies `partialApplyFst_tensor` to the above expansion and evaluates every GL weight.

For lower ordered cuts, a regular index $\delta$ and an arbitrary GL distribution $\Omega$, let $R_\delta$ evaluate the lower target row on the tensor with the transported negative test. By evaluation of the same finite sum, `pair` identifies `pairValue` with

$$ d^{-1}\,((\Omega\circ W)\otimes R_\delta) K(h). $$

This gives the expression to compare with the ordered Levi orbital integral. The comparison itself and principal preimages of the sampled tests require further input.
