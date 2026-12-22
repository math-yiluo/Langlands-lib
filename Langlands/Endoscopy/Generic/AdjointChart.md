# Classical trace forms and exponential charts

`AdjointChartStatement` supplies the geometric Fourier hypotheses for the local germ calculation in AGIKMS, Appendix D.3. It is an internal consequence of the trace decompositions and local exponential constructions. Over any characteristic-zero nonarchimedean local field $F$, take a scalar $c\in F^\times$.

* For the even special orthogonal group `evenPoints m d`, use $c\operatorname{tr}(XY)$ on the infinitesimal isometries.
* For the quasi-split unitary group of dimension $n$ attached to the quadratic field $E=F(\sqrt a)$, use $\tfrac{c}{2}\operatorname{Tr}_{E/F}(\operatorname{tr}(XY))$. Thus $c=1$ gives the half-trace convention of Appendix D.5 and $c=2$ gives the full field trace.

`evenLinearAdjoint` and `unitaryLinearAdjoint` equip the original conjugation actions with the laws for zero and addition. Each displayed form is symmetric, nondegenerate and invariant under that action. In each case there is an open partial homeomorphism $e$ from the Lie algebra to the group, defined at zero and sending it to one, with underlying matrix $\exp(Y)$ throughout its source. Every chart with this matrix formula satisfies

$$e(g\cdot Y)=g e(Y)g^{-1}$$

whenever both Lie algebra arguments belong to its source. There is no requirement that the source be conjugation invariant.
