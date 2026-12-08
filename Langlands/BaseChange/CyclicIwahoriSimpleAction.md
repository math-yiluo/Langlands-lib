# A simple Iwahori Hecke operator on principal-series coordinates

Let \(I\) be the standard Iwahori of \(\mathrm{GL}_{m+1}(F)\) and let
\(q\) be the cardinality of the residue field. For the transposition
\(s=(i,i+1)\), write \(T_s\) for the characteristic function of
\(I\dot s I\) divided by the Haar mass of \(I\). Take a scalar character
of the upper Borel that is trivial on its intersection with
\(\mathrm{GL}_{m+1}(\mathcal O_F)\). If \(f\) is fixed by \(I\) in its
smooth induction, let \(x(w)=f(\dot w^{-1})\).
`evaluate_simpleDoubleCoset` gives the coordinates of the integrated action
of \(T_s\) on \(f\):

\[
  (T_s x)(w) =
  \begin{cases}
    q\,x(sw), & w^{-1}i < w^{-1}(i+1),\\[2pt]
    x(sw) + (q-1)x(w), & w^{-1}(i+1) < w^{-1}i.
  \end{cases}
\]

`doubleCosetOperator_eq_sum` applies the actual convolution action to the
finite cosets of \(I\cap \dot s I\dot s^{-1}\) in \(I\). Normalizing the
indicator cancels the Haar mass of \(I\). The representative of each coset
can be replaced by \(u(a)=1+\widetilde a E_{i,i+1}\) because the
difference acts trivially on the vector after conjugation by \(\dot s\).
The coordinate at \(w\) is therefore the sum of
\(f(\dot w^{-1}u(a)\dot s)\) over the residue field.

In the first case, conjugating \(u(a)\) by \(\dot w^{-1}\) makes it an
integral upper transvection, so each summand equals \(x(sw)\). In the
second case the zero parameter still gives \(x(sw)\). For \(a\ne 0\),
its lift \(c=\widetilde a\) is an integral unit. The proof uses
`PositiveSpherical.permutation_inv_mul_transvectionUnit` to factor
\(\dot s^{-1}u(a)\) into an upper transvection of parameter \(c^{-1}\),
a diagonal matrix with entries \(-c^{-1},c\) at \(i,i+1\), and a lower
transvection of parameter \(c^{-1}\). Conjugating the upper and diagonal
factors by \(\dot w^{-1}\dot s\) puts them in the integral Borel.
The last factor moves across \(\dot s\) into an upper integral
transvection on the right. Left covariance and right \(I\)-invariance
then give \(x(w)\). The coefficient \(q-1\) counts the nonzero parameters.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.1–V.2 (printed p. 866)
and V.4 (printed pp. 868–869). The first sections give the finite Hecke
generators with Iwahori volume one. The restriction by inversion in V.4
gives the coordinate convention above. [Original paper](https://doi.org/10.4153/CJM-1991-049-5)
