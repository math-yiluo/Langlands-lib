# Localizing the kernel of stable projection

Write $V_A,V_B$ for the ordinary and stable subspaces of classes vanishing
over some neighborhood of the trace parameter $c$. The key equality is

$$V_A+\ker T = T^{-1}(V_B).$$

`stableOrbitalMatching` provides the projection, the matching rows and
their compatibility with any invariant constant on geometric conjugacy
classes. `orbitalTraceParameter` verifies this condition. In particular
all indices in a row have the same parameter as the stable index of that
row. It follows that $T(V_A)\subseteq V_B$.

For the other inclusion suppose $Tf$ vanishes over a neighborhood $V$
of $c$. The finite completion has a basis of clopen sets. The product
basis therefore gives a clopen box $U\subseteq V$ around $c$ with only
finitely many coordinates restricted, even for infinite $J$. By
`finitePlace_cut` there is an ordinary test class $b$ which has the
same evaluations as $f$ over $U$ and zero evaluations outside. Here
continuity, conjugation invariance and invariance under the specified
central subgroup are used on all group points. Over $U$ each matching
row of $b$ gives the value of $Tf$. Outside $U$ every term is zero.
Since the rows determine the stable test quotient, $Tb=0$. This gives
$f=(f-b)+b$ in the sum on the left.

The private lemma `stable_duality` derives both conclusions from this
equality. `leviOrbitalDetection` turns the restricted vanishing
hypothesis on ambient strongly regular points into $Tf\in V_B$, hence
$f\in V_A+\ker T$. Write $f=x+y$ with $x\in V_A$ and $y\in\ker T$,
and lift $y$ to a test function $g$ whose class lies in $\ker T$; the
ordinary germ of $f$ agrees with that of $g$, since $V_A^\perp$
annihilates $x$. Conversely, if the ordinary germs of $f$ and $g$ agree
on $V_A^\perp$, then $f-g\in V_A$ by algebraic duality, so $Tf\in V_B$.
The compatibility of $T$ with classes of test functions turns the
condition on $T$ of the class of $g$ into the vanishing of its stable
class.

Finally, take annihilators of the displayed equality. On the right,
write the preimage as the kernel of the composite of $T$ with the
quotient map by $V_B$ and use the range of its transpose.
