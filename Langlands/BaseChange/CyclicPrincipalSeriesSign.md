# The finite Hecke sign line in principal-series coordinates

Let \(I\) be the standard Iwahori of \(\mathrm{GL}_{m+1}(F)\).
Consider a scalar principal series whose inducing Borel character is
trivial on the integral Borel. Let \(q\) be the residue cardinality and
\(\ell(w)\) the number of inversions of a permutation \(w\).
In the inverse permutation coordinates \(x(w)=f(\dot w^{-1})\),
`isSignVector_iff_coordinates` proves that every simple normalized
double-coset operator sends \(f\) to \(-f\) exactly when
\[
  x(w)=x(1)(-q)^{-\ell(w)}
  \qquad\text{for all }w.
\]
The normalization divides each double-coset indicator by the Haar mass
of \(I\).

For \(s=(i,i+1)\), a descent \(w^{-1}(i+1)<w^{-1}i\) gives
\(\ell(sw)+1=\ell(w)\), by the right descent formula for the inverse
permutation. Evaluating the sign equation using
`evaluate_simpleDoubleCoset` gives \(x(sw)=-q\,x(w)\) at such a descent.
Every nonidentity inverse permutation has an adjacent descent, so
induction on \(\ell(w)\) gives the displayed formula. For the converse,
the displayed powers satisfy the descent recurrence. Applying it at
\(sw\) gives \(q\,x(sw)=-x(w)\) for an ascent at \(w\). These identities
give the two sign equations for the actual operators.

`signVector` constructs the vector with \(x(1)=1\) by inverting the
evaluation equivalence. `existsUnique_signVector` uses the coordinate
formula to prove uniqueness.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.2(1) (printed p. 866)
and V.4, sign character and its line (printed pp. 869–870). The inverse
evaluation coordinates express the coefficients of the sign vector in
V.2(1). [Original paper](https://doi.org/10.4153/CJM-1991-049-5)
