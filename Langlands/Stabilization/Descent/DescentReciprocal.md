# The reciprocal expression before refinement

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.3.2–3.3, pp. 789–790 and VII.5.8, pp. 828–830, display opposite powers of the fixed component order. `DescentReciprocal` defines a second expression for comparison. The original `System.Parameters.expansion` retains its meaning.

For an inner occurrence $i$ and parameter $y$, let $m_i(y)$ count `Input.FixedXi` at the chosen rational representative. If $B_i(y)$ is `P.descended R D i y`, put

$$
B_i^-(y)=m_i(y)^{-2}B_i(y).
$$

`value` is $B_i^-$. On the elliptic, good-level locus its formula is $m_i(y)^{-1}$ times the Tamagawa ratio times stable unipotent descent, with the same tests and measures as in `DescentXi.base`. The first assertion of `DescentReciprocalStatement` also characterizes equality $B_i^-(y)=B_i(y)$ by $m_i(y)=1$ or $B_i(y)=0$.

The comparison expansion uses the same weighted transfer maps, parameter norms and principal occurrence as the one in VII.3.3. Each inner summand is evaluated using $B^-$. No change is made to the recursively defined stable coefficient.

For the second assertion fix $x$ with finite eligible fibres and continuous Weyl actions. Use the chamber and component comparisons and assume the local data of `DescentCorrection.Local` at the zero test for every normalized pair over $x$. Only the component diagrams and projections from those data are needed here. They identify each triple's source chamber order with the actual fixed component order. Applying the pair count of VII.5.1, pp. 812–813, to $B^-$ gives

$$
\operatorname{expansion}^-(x)=|S|^{-1}\sum_{p\in S}
  \bigl(\operatorname{refined}(p)-\operatorname{excess}(p)\bigr),
$$

where $S$ is the fibre of normalized pairs. In particular the pair identity in `DescentCorrectionStatement` implies equality of the invariant coefficient and this comparison expression. No vanishing of the excess or equality to the original expansion is assumed here.
