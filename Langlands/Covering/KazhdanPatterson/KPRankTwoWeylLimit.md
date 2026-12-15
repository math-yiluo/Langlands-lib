# The diagonal limit of the rank-two Weyl sum

`WeylEstimate` abstracts the four terms that occur when the two Weyl actions on a one-dimensional imaginary parameter are the two signs. The model comes from the main term in `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. This module proves a calculus implication with the off-wall bound as a hypothesis.

Write

$$Q_r(t,A,B)=\frac{e^{irt}A-e^{-irt}B}{it}.$$

The estimate bounds the error in approximating $J(x,y)$ on a square by
$Q_r(x-y,a,b)+Q_r(x+y,c,d)$ where each coefficient is evaluated at $(x,y)$ and $x\ne\pm y$. At an interior point $(s,s)$ with $s\ne 0$, assume continuity in the first variable for $J,c,d$ and differentiability in that variable for $a,b$. Then `WeylEstimate.diagonal` gives $a(s,s)=b(s,s)$ and the same error bound with main term

$$2ra(s,s)+\frac{\partial_1 a(s,s)-\partial_1 b(s,s)}{i}
 +\pi\,\mathrm{pairedPole}(c_\Delta,d_\Delta,r/\pi,s),$$

where $c_\Delta(x)=c(x,x)$ and likewise for $d$. The factor $\pi$ converts $2is$ to the Fourier denominator $2\pi is$.

Indeed, put $x=s+t$ and subtract the continuous second quotient from $J$. Multiplying the remaining inequality by $|it|$ and taking $t\to0$ forces the numerator to vanish at zero. `weylQuotient_limit_bound` then evaluates the limit by the derivative of that numerator. At the origin both denominators vanish. `WeylEstimate.origin` uses continuity along the axes and takes residues on $(t,0)$ and $(0,t)$. This gives both the sum and the difference of the residues, hence $a(0,0)=b(0,0)$ and $c(0,0)=d(0,0)$. The latter equality supplies the matching of values at zero used in the integrated paired-pole limit.
