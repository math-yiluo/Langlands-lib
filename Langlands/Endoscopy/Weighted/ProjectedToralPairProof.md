# Transport of the two projected toral arguments

`projectedToralPair` proves `ProjectedToralPairStatement` in
[`ProjectedToralPair`](ProjectedToralPair.md). Let \(\psi:A\to B\) be a
rational isogeny of the two cover data, \(K\) a field of characteristic
zero in which `ToralUnits ψ K` holds, and write \(j\) for
`toralTransport ψ K`. Let \(x,y\) be the two `CoverProjection`s with
character identifications \(e_1=\)`x.characters`,
\(e_2=\)`y.characters`, let \(\varphi\) and \(z\) be as in the
statement, and write \(\operatorname{res}_A,\operatorname{res}_B\) for
`coverRestriction` through \(e_1,e_2\). The proof is the derived
character calculation of the statement page: lift a multiple of each
cover character to a character with zero central restriction, apply
both fields of `ProjectionSquare`, and cancel the multiple.

## Agreement at lifted characters

`ProjectionSquare.transport_eq_of_central_zero` treats a character
\(\chi\) of \(L\) whose restriction to the connected center is zero. Put
\(b_\chi=\operatorname{res}_B((\varphi\chi)_1)\) and
\(a_\chi=\operatorname{res}_A(\chi)\). The field `restriction` says that
\(\psi^*\) maps the rationalization of \(b_\chi\) to that of \(a_\chi\).
This is the graph condition of
[`toralTransport_eval`](PairedToralLabelProof.md), so
\[
  j(x.\mathrm{point})(b_\chi)=x.\mathrm{point}(a_\chi)
    =x.\mathrm{derived}\bigl((\mathrm{centralPull}_L\chi)_2\bigr).
\]
The field `centers` gives \((\mathrm{centralPull}_H(\varphi\chi)_1)_1=0\)
and \((\varphi\chi)_2=0\). The equation `splits` of \(x\) at \(\chi\) and
of \(y\) at \((\varphi\chi)_1\) therefore lose their central terms:
\[
  x.\mathrm{value}(\chi)=x.\mathrm{derived}\bigl((\mathrm{centralPull}_L\chi)_2\bigr),\qquad
  y.\mathrm{value}((\varphi\chi)_1)=y.\mathrm{derived}\bigl((\mathrm{centralPull}_H(\varphi\chi)_1)_2\bigr)
    =y.\mathrm{point}(b_\chi).
\]
The hypothesis on the original vectors gives
\(x.\mathrm{value}(\chi)=y.\mathrm{value}((\varphi\chi)_1)+z((\varphi\chi)_2)
=y.\mathrm{value}((\varphi\chi)_1)\). Combining the three equations,
\(j(x.\mathrm{point})(b_\chi)=y.\mathrm{point}(b_\chi)\).

## Every character of the second cover

Let \(b\) be a character of \(B\) and \(s\) the second index of
\(\psi\) (`secondIndex`). Since \(s\) is the relative index of the image of
\(A.X\) in the image of \(B.X\) under \(\psi^*\), Mathlib's
`AddSubgroup.nsmul_relIndex_mem` gives \(a\in A.X\) whose rationalization
is \(s\,\psi^*(b)\). The denominator hypothesis gives \(n\neq 0\) and
\(\chi\in L.X\) with \(\mathrm{centralPull}_L\chi=n\,(0,e_1a)\). Then
\(\chi\) has zero central restriction and
\(\operatorname{res}_A(\chi)=e_1^{-1}(n\,e_1a)=na\). By `restriction`,
\(\psi^*(b_\chi)=na=ns\,\psi^*(b)\) rationally. Since \(\psi^*\) is a
linear equivalence and rationalization of the free lattice \(B.X\) is
injective (`characterRatMap_injective`), \(b_\chi=(ns)\,b\).

The previous section and additivity of both points give
\(ns\cdot j(x.\mathrm{point})(b)=ns\cdot y.\mathrm{point}(b)\) in \(K\).
Here \(n\neq0\) in \(K\) because \(K\) has characteristic zero, and
\(s\) is a unit in \(K\) by `ToralUnits`. Cancelling \(ns\) gives
\(j(x.\mathrm{point})(b)=y.\mathrm{point}(b)\) for every \(b\), which is
the statement.

Only the second index and the common denominator \(n\) of the first
central pullback are cleared in the proof. The first index and the unit
\(2\) of `ToralUnits` enter only through the definition of
`toralTransport`.
