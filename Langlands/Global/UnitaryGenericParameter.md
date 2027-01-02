# Unramified standard lift of a unitary discrete summand

`Langlands.Global.UnitaryMatrixModel.IsGenericGlobalParameter` describes
what can be read from the finite spherical components of the standard lift
in C. P. Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, arXiv:1206.0882v5, Lemma 3.3.2(2), pp. 55–56. Use the
principal embedding with trivial character. See also §2.4, p. 31 for the
two projections at a split place and (7.1.1), p. 190 for the unramified
characters in the field case.

## Cuspidal support

Take a quadratic extension of number fields \(L/K\) with basis \(\beta\)
and nontrivial automorphism \(\sigma\). Write \(d=2n\) for `b = .sp`
and \(d=2n+1\) for `b = .oddSO`. These tags record the shape of the
signed antidiagonal. The group \(G=\texttt{signedGroup β σ b n}\) is
unitary in both cases. We use the predicate for an irreducible discrete
summand \(P\) of its automorphic quotient, with the positive split central
torus data and invariant measure of `IsDiscreteGlobalization`. Use the
right action \(R\) on this quotient. Fix a finite place \(u\) of \(K\)
so that \(L/K\) is unramified at all other finite places.

For each \(m\), `D m` gives `GeneralLinearCuspidalData L m`, including
the right action on the cuspidal spectrum of \(\mathrm{GL}_m(\mathbf A_L)\)
modulo the positive real split centre. The conditions on \((N_j,P_j)_{j<r}\)
are as follows.

* Each \(N_j>0\) and \(P_j=\texttt{Pc j}\) is an irreducible closed
  summand of that cuspidal spectrum in degree \(N_j\).
* The dependent pairs \((N_j,P_j)\) are distinct and \(\sum_j N_j=d\).
  Multiplicity one for the cuspidal spectrum identifies distinct summands
  in the same degree with inequivalent representations.
* At each finite \(v\ne u\), `MatchesAt` holds for the action
  \(g\mapsto R(\operatorname{ofPlace}_v(g))\) on \(P\), as detailed below.

This records a multiplicity-free cuspidal sum with no auxiliary Arthur
\(\mathrm{SL}_2\). A conjugate self-dual cuspidal representation is trivial
on the positive real split centre because its central character is its
own inverse there and the centre in question is connected. The predicate
itself imposes no separate parity or conjugate self-duality test, no
archimedean conditions and no packet condition at \(u\). Discreteness of
\(P\) and unramifiedness of the extension away from \(u\) are supplied
separately in the globalization. For \(d=0\) positivity forces \(r=0\).

## Spherical tests

`HasSphericalEigencharacter` requires a nonzero fixed vector. On every
fixed vector each double coset sum acts by the corresponding sum on the
normalized spherical function with prescribed restriction to the Borel.
We use upper triangular Borels and give the inducing character **including**
\(\delta_B^{1/2}\). All lists are multisets in \(\mathbf C\), recording
multiplicity without a choice of order.

For \(w\) over \(v\), `HasGLMultiset D N Pc w S` requires a list
\(s_j\in(\mathbf C^\times)^{N_j}\) for each summand, of multiset union
\(S\). The test on \(P_j\) uses `placeInclusion` at \(w\), the integral
subgroup and `generalLinearSatakeCharacter`. For diagonal entries \(a_k\)
with indices starting at zero its value is
\[
 \prod_{k=0}^{N_j-1}\big(s_{jk}q_w^{-(N_j-1-2k)/2}\big)^{\operatorname{ord}_w(a_k)}.
\]
Here \(q_w\) is the residue cardinality and a uniformizer has order one.

For every topological presentation of \(K_v\) by a p-adic field \(F\),
`MatchesAt` has the following two clauses. The arithmetic alternatives
are those of `LocalPresentationsStatement`.

* For each ordered split pair \((w,w')\) with the specified compatible
  identifications, take any `SplitComparison` for the embedding at \(w\).
  Pull back the action by its map from \(\mathrm{GL}_d(F)\). The test on
  \(P\) is the general linear one with some list \(t\) of length \(d\),
  using the integral subgroup and the identification with \(K_v\).
  The required GL multisets at \(w,w'\) are respectively \(\{t_i\}\) and
  \(\{t_i^{-1}\}\). Indeed the second projection is inverse transpose up
  to conjugation. This gives exactly the contragredient class.
* In every field presentation \(E/F\) at the unique \(w\), pull back
  the action by `finitePointsHomeomorph` and use the standard
  `QuasiSplitUnitary.integralModel`. Intersect the upper triangular
  subgroup over \(E\) with the unitary group. For some
  \(t\in(\mathbf C^\times)^n\), `inertSatakeCharacter` on this Borel is
  \[
    \prod_{i=0}^{n-1}\big(t_i q_w^{-(d-1-2i)/2}\big)^{\operatorname{ord}_w(a_i)}
  \]
  in the first \(n\) diagonal entries. `inertMultiset` requires at \(w\)
  all the \(t_i,t_i^{-1}\) and, for odd \(d\), one additional \(1\).

For the last formula the relative positive roots \(e_i\pm e_j\) for
\(i<j\) have multiplicity two, \(2e_i\) has multiplicity one, and in
odd dimension \(e_i\) also occurs with multiplicity two. These counts
come from paired strictly upper triangular entries over \(E\) and a
single base-field coordinate on each antidiagonal root space. The
half sum has coefficient \(2(n-1-i)+1\) in even dimension and one more
in odd dimension. Thus the modulus contributes
\(q_v^{-(d-1-2i)}=q_w^{-(d-1-2i)/2}\) per uniformizer. For the untwisted
lift, the two torus characters on opposite axes are conjugate inverses.
Conjugation preserves the normalized order, so their unramified values
are inverse. The norm-one middle torus is compact and its spherical
character is trivial. This calculation uses Frobenius over \(L_w\) and
explains why the parameters \(t_i\) occur to the first power.
