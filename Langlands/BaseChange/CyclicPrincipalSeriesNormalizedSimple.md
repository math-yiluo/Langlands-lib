# A sign-normalized simple intertwiner in Weyl coordinates

Let \(s=(i,i+1)\), let \(q\) be the residue cardinality, and put
\(a=z_i/z_{i+1}\) for the source principal series. The
`rightSimple` operator \(T_s^R\) on inverse Weyl coordinates is the
finite left simple formula transported by \(w\mapsto w^{-1}\).
It acts by \(q\,x(ws)\) when \(w(i)<w(i+1)\) and by
\(x(ws)+(q-1)x(w)\) in descent.

`normalizedSimple` is the rational coordinate operator
\[
 R_s(a)=\frac{(1-a)T_s^R+(q-1)a\,\mathrm{id}}{1-qa}.
\]
The ratio in the target series is \(b=a^{-1}\).
`normalizedSimple_apply_targetRatio` writes the same operator as
\(((b-1)T_s^R+(q-1)\mathrm{id})/(b-q)\), as in the localization
of the Hecke algebra used by Waldspurger.

For \(|a|<1\) and \(1-qa\ne 0\), with additive Haar mass
\(\mu(\mathcal O_F)=1\), `normalizedSimple_eq_intertwining` gives the
actual standard integral in these coordinates multiplied by
\(q(1-a)/(1-qa)\). The proof substitutes the two-coordinate formula from
`simpleIntertwining` and simplifies in each Weyl order. The sign
coordinates have right simple eigenvalue \(-1\), by the inversion count
recurrence for right descents. Substitution then gives
\(R_s(a)x=-x\) on the sign line.

At source ratio \(a=q\), the formula becomes
\((T_s^R-q\,\mathrm{id})/(q+1)\). The quadratic relation for \(T_s^R\)
shows that its image is the simple right sign space. On that space the
wall operator is minus the identity, so each sign vector is the image
of its negative.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.2, localized
generators (printed p. 867), and V.4(3) (printed pp. 869–870).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
