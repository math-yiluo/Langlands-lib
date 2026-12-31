# Frobenius defects of the ordinary Lie chart

Fix an ordinary chart $A$ at a regular parameter $b$. Let $T$ be its centralizing torus and let $L$ be the completion of the maximal unramified extension. A lift of geometric Frobenius induces the automorphism `torusFrob` of $T(L)$, denoted by $t$.

For a rational Levi class $c$, let $g_c$ be the transporter chosen by the completed chart. Its inverse sends the base vector to the representative of $c$. The chart gives a point `completedDefect` in $T(L)$. Under the inclusion $i:T\to G$ the point satisfies

$$
i(a_c)=g_c\,\tau(g_c)^{-1}.
$$

This is `completedDefect_eq`, obtained by applying the chart's twist equation to the coset of $g_c$ and evaluating the defect on that coset.

The isomorphism `twistEquiv` from $T(L)/(1-t)T(L)$ to the Galois coinvariants of $X_*(T)$ satisfies

$$
 [a_c]\longmapsto -\operatorname{index}_A(c)
$$

for **all** rational classes simultaneously. In `twistEquiv_defect` the right side is written as the inverse in the multiplicative version of the cocharacter group.

For the proof, apply `GeometricLie.completed_torus_twists` to $T$. To compute the image of a point, it suffices to establish its value using the two compatibilities in `TorusTwistComparison`. The inverse-transporter equation from the completed chart and the displayed defect equation are exactly the two identities needed by `OrdinaryChart.defect_index` from `OrdinaryTwistSign`. That result gives the negative sign for every compatible comparison. Choosing the resulting isomorphism once gives the stated formula independently of the class and its integral cells.
