# Agreement on units for rank-one sources of spherical lifts

Let $E/F$ be cyclic of degree $d$ over a characteristic-zero nonarchimedean local field. Fix the generator, norm character, basis and scalar data of `IsKappaLift`. Suppose $\tau,\tau'$ are irreducible square-integrable representations of $\mathrm{GL}_1(E)$ with irreducible admissible generic lifts $\pi,\pi'$ to $\mathrm{GL}_d(F)$. Assume both twisted traces on the integral subgroup indicator are nonzero for a common Haar measure. Then `KPTameCyclicUnitTraceUnique` asserts that every element of $\mathrm{GL}_1(E)$ of determinant order zero acts by a common complex scalar on the two source representations.

The proof `kpTameCyclicUnitTraceUnique` derives this from the pair formula for cyclic induction. The image of the integrated action of the indicator lies in the space of integral-subgroup fixed vectors. A vanishing fixed space would therefore force the twisted trace to be zero. Thus both lifts are spherical, and `kpSphericalPairDegree` gives degree $d^2$ for the polynomial $P$ of $\pi$ paired with the smooth dual of $\pi'$.

The contragredient lift theorem and the pair formula from weak induction globalization and temperedness give

$$P(X)=\prod_{k=0}^{d-1}Q_k(X^a),\qquad q_E=q_F^a.$$

Transport of the smooth dual across the Galois action identifies $Q_k$ with the polynomial of $\tau$ paired with the dual of the $k$-th conjugate of $\tau'$. The conjugates remain irreducible and square integrable. Each $Q_k$ has degree at most one by `kpRankOnePairDegree`. The residue cardinality formula identifies $a$ with the residue degree, which divides $d$ by the ramification index formula. Hence each substituted polynomial has degree at most $d$. If $Q_0$ were constant, the sum of these $d$ degrees would be strictly less than $d^2$, contradicting the degree of the product. The zeroth conjugate is $\tau'$ itself, so the positive-degree clause of `kpRankOnePairDegree` gives the conclusion.
