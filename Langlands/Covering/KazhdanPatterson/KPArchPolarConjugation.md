# Conjugation and squares for the polar section

For a covering homomorphism of topological groups to real $\mathrm{GL}_2$, `PolarSection.lift_conj` says the normalized section of `KPArchPolarLift` respects conjugation by any element of the covering group when the base matrix $g$ has positive determinant and normalized trace greater than $-2$. Under the stronger condition of positive normalized trace, `PolarSection.lift_sq` gives $\sigma(g^2)=\sigma(g)^2$.

These are consequences of path lifting. Put $r=\sqrt{\det g}$ and $A(t)=(1-t)I+tg$ for $0\le t\le1$. The determinant of `segmentMatrix` is
$$
 (1-t-tr)^2+t(1-t)(\operatorname{tr}(g)+2r).
$$
The second term is positive in the interior by the normalized trace bound. The endpoints also have positive determinant, giving the path `polarPath` in the group. Moreover $\sqrt{\det A(t)}\ge tr-(1-t)$, where $tr$ denotes the product $t\cdot r$. Adding twice this lower bound to the trace of $A(t)$ gives $t(\operatorname{tr}(g)+2r)$, positive for $t>0$. At $t=0$ the normalized trace is two. Thus the path stays in the same trace region and lies in the polar domain since `lengthParam` is at least two.

The trace bound survives conjugation. Lifting the conjugated path by the section and conjugating the lifted path give continuous lifts with the same initial value. Uniqueness gives equality at the endpoint. For positive normalized trace the whole path has positive trace. Its pointwise square has normalized trace greater than $-2$ by `realTrace_sq`, obtained by expanding the trace of a square with normalized determinant one. The same uniqueness argument then compares the two lifts of the squared path.
