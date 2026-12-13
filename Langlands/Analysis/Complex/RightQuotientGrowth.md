# Growth of a quotient with one possible simple pole

`HasRightQuotientGrowth M` asks for an entire $G$ nonzero somewhere, of
exponential growth on every vertical strip, and an $F$ of exponential growth
on right strips such that $GM=F$ outside a discrete exceptional set. This
condition concerns large heights and does not require $F$ to be continuous.

Let $N$ be analytic at every point of the closed right half-plane and agree
with $(z-1)M(z)$ on a punctured neighborhood of each such point. If $M$ is
bounded on both edges of $0\le\Re z\le a$, with $a>0$, then
`HasRightQuotientGrowth.linear_bound` gives $|N(z)|\le L(1+|\Im z|)$ on
that strip for some $L\ge0$.

The proof applies `norm_le_on_verticalStrip_of_rightQuotient` to
$Q(z)=N(z)/((z+1)C)$, where $C$ dominates one and both boundary bounds.
The factor $(z-1)/(z+1)$ has modulus at most one on the closed right
half-plane. Thus $|Q|\le1$ on the edges, and the bound for $F$ gives the
required growth for $GQ$. For both deductions the proof takes a limit along
the vertical line through each point, using the product equations in a
punctured neighborhood and continuity of the analytic functions and the
majorant. Raising the height threshold by one keeps nearby points in the
range of the estimate. The final bound follows from
$|z+1|\le(a+1)(1+|\Im z|)$.
