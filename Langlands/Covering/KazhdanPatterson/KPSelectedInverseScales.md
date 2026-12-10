# Cancellation of the selected-place rank-one inverse scales

Let \(K\) be a number field, \(n\) a nonzero natural number, and
\(\chi\) a Hecke character. Let \(S\) be a finite set of finite places
containing every \(v\) with \(|n|_v\ne 1\). Write \(b_K\) for the
positive covolume `kpSelectedPlaceCovolume` and take \(e,e'\in\mathbb C\)
satisfying \(ee'=b_K^2\prod_{v\in S}q_v^{f_v(\chi)}\).
`kpSelectedInverseScales` proves
\[
(b_K^{-1}e)(b_K^{-1}e')
\left(\prod_{v\mid\infty} n^{\operatorname{mult}(v)}\right)
\left(\prod_{v\in S}|n|_v q_v^{-f_v(\chi)}\right)=1 .
\]
The finite factors are the rank-one inverse scales for measures giving
the local integer rings volume one.

The proof applies the idelic product formula to the principal idele of
the nonzero degree \(n\). The infinite parts are the ordinary absolute
value of \(n\) raised to the place multiplicities. At every finite place
outside the selected set \(S\), tameness says that the absolute value of
\(n\) is one. The proof uses `NumberField.FinitePlace.norm_embedding` to
identify this absolute value with the norm in the finite completion.
The remaining finite norms and all infinite degree factors therefore
multiply to one. The prescribed value of \(ee'\) cancels the inverse
covolume powers and the inverse conductor norm.
