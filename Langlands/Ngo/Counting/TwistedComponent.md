# Frobenius orbits of geometric components

Let $A$ be a finite type domain over a finite field $k$, let $\Omega$ be an algebraic closure and write $C=\Omega\otimes_k A$. Write $F$ for arithmetic Frobenius on the scalar factor. Some minimal prime $P$ of $C$ has the property that the ideals $(F^n)^{-1}P$ for $n>0$ run over all minimal primes of $C$.

Indeed, the injection $A\to C$ allows us to choose a minimal prime $P$ contracting to zero. Intersect all its positive inverse translates. This intersection is stable under $F$. If it were nonzero, `exists_tmul_mem_of_stable` would give a nonzero $y\in A$ with $1\otimes y$ in the intersection. As $F$ fixes this tensor it belongs to $P$, contradicting the choice of $P$. The translates are minimal primes and there are only finitely many by Noetherianity. Every minimal prime contains their zero intersection and thus one translate, which it must equal.

For a $k$-automorphism $r$ of $A$ let $R=1\otimes r$. Apply the orbit result to the inverse image of $P$ by $R^{-1}$. It gives a positive $n$ such that `twistedFrob`, the composite $F^nR$, stabilizes $P$. Its $m$-th power acts by $F^{nm}$ on scalars and $r^m$ on the other factor. If $r$ has finite order, the twisted action is locally periodic by tensor induction.

This is an auxiliary step toward a twisted point argument for the use of Frobenius comparisons over finite extensions in Ngô §8.8.3. It allows the initial variety to have more than one geometric component.
