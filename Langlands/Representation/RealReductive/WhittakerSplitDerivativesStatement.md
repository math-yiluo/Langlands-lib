# Moving derivatives across inverse split translates

`ParabolicPair.WhittakerSplitDerivatives` is a Lie algebra lemma for estimating derivatives of Jacquet integrals. Write $V$ for the smooth vectors of a Hilbert representation $\pi$, and $d\pi(w)$ for a word of Lie derivatives. Let $\omega$ be a complex linear functional on $V$ that is an eigenfunctional for every direction in the nilradical. Assume that each simple restricted root space has a direction with a nonzero eigenvalue.

For every $L$ in the complex span of the $\omega\circ d\pi(w)$ there is a **single** operator $D$ in the complex span of the $d\pi(w)$ such that
$$
 L(\pi(\exp H)^{-1}x)=\omega(\pi(\exp H)^{-1}Dx)
$$
for all split $H$ and smooth $x$. The statement requires neither continuity of $\omega$ nor equivariance of $L$.

This internal identity comes from the bracket relation on smooth vectors and the restricted root decomposition. Commuting a negative root derivative across the translate costs an exponential of a negative root. By `exists_sum_simpleRestrictedRoots`, each such factor is a product of inverse simple-root exponentials. Each can be produced by applying a positive simple-root operator to the input and dividing by its eigenvalue on $\omega$. This is useful when the growth estimate for $\omega$ should have the same exponent for all the functionals $L$.
