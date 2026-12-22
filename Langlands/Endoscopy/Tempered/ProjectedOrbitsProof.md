# Transporting matches under independent outer averages

The theorem `projectedOrbits` proves `ProjectedOrbitsStatement`. The proof is a direct computation with the raw orbital sums `Orbits.raw`. Besides the hypotheses of the statement it uses three results of the Library:

* `Orbits.Coordinates.raw_comp`: if two weighted lists are in orbital coordinates for a change of variable $e$ that carries the measure of the first group to the measure of the second, then $O(\varphi\circ e)=O'(\varphi)$ for every function $\varphi$. The quotient measures enter through this lemma, by transport of the ambient and centralizer measures.
* `Orbits.form_apply`: on the reference space `smoothSpace` the raw sum is the value of the linear functional `Orbits.form`, so it is additive and commutes with scalars on Schwartz–Bruhat tests.
* `TablePlace.realizeAverage`: under the invariance and realization hypotheses of the statement there is a source test map $\varphi$ with `D.space.eval (φ f) = outerAverage P.c f ∘ e` for every test $f$.

The proof uses no stabilization, local intertwining relation or scalar identity.

## Averaging one list

Let $A$ and $A'$ be weighted lists on the reference space of a group with Haar measure $\mu$, and let $a$ be an automorphism with $a^{-1}_*\mu=\mu$ such that $A$ and $A'$ are in orbital coordinates for $a^{-1}$. Since `outerAverage a f` is $\frac12(f+f\circ a^{-1})$, linearity and `raw_comp` give
\[
 A\left(\frac{f+f\circ a^{-1}}2\right)
 =\frac{A(f)+A'(f)}2 .
\]
This is the private lemma `raw_average_move`.

## Averaging a matched pair

Suppose `CovariantOrbits A B a b`, and let $f$ and $s$ be tests with $A_\gamma(f)=B_\gamma(s)$ at every regular index $\gamma$. For a given $\gamma$, covariance supplies one index $\gamma'$ such that $a^{-1}$ carries $A_\gamma$ to $A_{\gamma'}$ and $b^{-1}$ carries $B_\gamma$ to $B_{\gamma'}$ in orbital coordinates. The formula above on both sides and the matching at $\gamma$ and at $\gamma'$ give
\[
 A_\gamma(\operatorname{av}_a f)=\frac{A_\gamma(f)+A_{\gamma'}(f)}2
 =\frac{B_\gamma(s)+B_{\gamma'}(s)}2=B_\gamma(\operatorname{av}_b s),
\]
so the averaged tests again match at every index (private lemma `average_move`). Each covariance hypothesis supplies its own index $\gamma'$, so the two automorphisms of the statement may move $\gamma$ to different regular indices.

## The two source averages

Write $C=P.c$. The private lemma `source_averages` proves $\operatorname{av}_{a_2}(\operatorname{av}_{a_1}f)=\operatorname{av}_C f$ in the three admissible cases $(a_1,a_2)=(C,C),(C,1),(1,C)$. Averaging by the identity does not change a test. For $(C,C)$, the involution satisfies $C^{-1}=C$, so
\[
 \frac12\left(\frac{f(x)+f(Cx)}2+\frac{f(Cx)+f(C^2x)}2\right)=\frac{f(x)+f(Cx)}2 .
\]

## Proof of the statement

Choose $\varphi$ by `realizeAverage`. The chart $e$, its measure hypothesis and `OnOccurrences` then give `SourceAt` for $\varphi$. Along the coordinates of $T.\mathrm{transfer}\,\gamma$ and $A_\gamma$ for $e$, `raw_comp` gives
\[
 (T.\mathrm{transfer}\,\gamma)(\varphi f)=A_\gamma(\operatorname{av}_C f)
\]
for every test $f$ and every $\gamma$. For `ProjectedAt` take the chart $\delta$ of the statement with multiplier $1$. Its first two clauses are the hypotheses that the target realizes every Schwartz–Bruhat test and that its distribution equals `productForm` after extension along $\delta$.

*Pure packet matches.* Let the extension of $f$ match a pair $p$, and write $t_p(x)$ for the product test at $\beta(x)$. The hypothesis on pure matches supplies an index $\gamma'$ with $A_\gamma$ carried to $A_{\gamma'}$ by $C^{-1}$ and $B_{\gamma'}(t_p)=B_\gamma(t_p)$. The formula for one list and the raw identity at $\gamma$ and at $\gamma'$ give
\[
 A_\gamma(\operatorname{av}_C f)=\frac{B_\gamma(t_p)+B_{\gamma'}(t_p)}2=B_\gamma(t_p),
\]
without averaging the product test. Along the coordinates of $T.\mathrm{stable}\,\gamma$ and $B_\gamma$ for $\beta^{-1}\delta$, `raw_comp` turns $B_\gamma(t_p)$ into the stable sum of $t_p\circ\beta^{-1}\delta$, which is the product test at $\delta(y)$ because $\beta\beta^{-1}$ is the identity.

*Connected matches.* Let $(f,1\cdot s)$ satisfy the matching relation, so $(f,s)$ does. The hypothesis on connected matches gives $A_\gamma(f)=B_\gamma(s)$ at every $\gamma$. Averaging this pair first with $(a_1,c\times1)$ and then with $(a_2,1\times d)$ gives
\[
 A_\gamma(\operatorname{av}_{a_2}\operatorname{av}_{a_1}f)=B_\gamma(\texttt{projectPair}\ c\ d\ s),
\]
since `projectPair c d s` averages first by $c\times1$ and then by $1\times d$. The left side is $A_\gamma(\operatorname{av}_C f)$ by `source_averages`, and `raw_comp` along the target coordinates turns the right side into the stable sum of the test $y\mapsto \texttt{projectPair}\ c\ d\ s\,(\beta^{-1}\delta y)$.

Both clauses use the same source map $\varphi$, which proves `ProjectedAt` with multiplier one.
