# Elimination of Whittaker distributions on the intersection locus

`bruhatDistributionVanishing` applies `linearFieldDistributionVanishing` to two families of multiplication operators on the ambient real algebra.

## Infinitesimal equations

For a smooth flow $k(t,x)$ on the unit locus with inverse $k(-t,\cdot)$ and velocity $D(x)$, suppose the distribution transforms by a differentiable scalar $\xi(t)$ under pullback. The lemma `flow_eigen` gives
\[
T\big(x\mapsto da_x(D(x))\big)=\xi'(0)T(a)
\]
whenever the derivative test is given. For $|t|<1$ the translated support lies in the image of $[-1,1]\times\operatorname{tsupp}(a)$ by $k$. Adjoin the support of the derivative test to this compact subset of the units and restrict the functional to tests supported there. The chain rule identifies the partial derivative of the joint family, so `hasDerivAt_fixedSupportTestFamily` and uniqueness of the derivative give the equation.

Following the character calculation in `ArchimedeanJacquetGradingProof`, `cell_frequency` pulls the real frequency from `subgroupCharacterDifferential` back by the adjoint of the long representative. Its restriction $F$ to the first nilradical kills brackets and is nonzero on each simple root space. Indeed the character value on an exponential is $\exp(iF(X))$, so a nontrivial value forces $F(X)\ne 0$. The two test pullbacks have velocities $-Xx$ and $xY$, with eigenvalues $iF(X)$ and zero respectively.

## Grading and stabilizer

For each minimal pair choose a split element taking value one under each simple root. The weights of the positive root spaces are positive integers by expansion in simple roots. `graded_generators` selects a finite spanning family of such eigenvectors in each nilradical. For the two split elements $d,e$, the endomorphism $x\mapsto dx-xe$ grades both families of fields by the corresponding weights, since right multiplication reverses the order of composition.

At a support point represented by $g$, `genericStabilizer` yields an $X$ in the first nilradical with $F(X)\ne0$ and $Y=\operatorname{Ad}(g^{-1})X$ in the second. Expanding both vectors in the chosen families gives a real linear relation between the fields at that point by $-Xg+gY=0$. The same combination of imaginary parts of eigenvalues equals $F(X)$. These are exactly the two conditions of the linear field vanishing theorem.
