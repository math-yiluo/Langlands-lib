# Character coefficients of twisted class masses

`TwistedClassMass` gives an elementary inversion and averaging argument for use with a truncated point count. Let $S$ be a finite abelian group, $C$ a finite set of classes with invariant $i:C\to S$, and $w_c$ their complex masses. For $\chi\in\widehat S$, `ClassSpectrum` says that $z=T_\chi$ for a family of scalars satisfying
$$\sum_{\psi\in\widehat S}\psi(l)T_\psi=\sum_{i(c)=-l} w_c\qquad(l\in S).$$
Multiplying by $\chi(-l)$ and summing over $l$ selects $|S|T_\chi$ by character orthogonality. The contribution of $c$ comes from $l=-i(c)$, giving $|S|z=\sum_c\chi(i(c))w_c$.

Now let the masses be integrable functions of a parameter on a measure space. Suppose that almost everywhere such a family exists with the same chosen coefficient $z$. The other coefficients may vary freely. `ClassSpectrum.integral` integrates the preceding identity, moving the finite class sum outside the integral. No measurable choice of spectra is needed.

In `ClassSpectrum.count`, the real measure $V$ of the parameter space is nonzero, hence positive and finite, and the integrated character sum is assumed to be $a q^r J$. With $n=|S|$ the result is $z=(a/V)q^r J/n$. This separates the index of the symmetry group from the volume of the parameter domain. Identifying these masses with geometric fixed point counts is a separate input.
