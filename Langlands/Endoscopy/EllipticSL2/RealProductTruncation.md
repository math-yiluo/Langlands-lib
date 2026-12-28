# Truncating the principal comparison for elliptic SL₂

Let \(K\) be a number field, \(d\in K\), and \(x\) a unit of the quadratic
algebra with radicand \(d\). For a finite set \(T\) of finite places,
`truncatedProduct` and `omittedProduct` are the two factors
\[
 B_T(x)=\prod_{v\in T}|N(x)|_v,\qquad
 D_T(x)=\prod_{v\notin T}|N(x)|_v
\]
in complex units. Here \(N\) is the algebra norm to \(K\), with the
normalization of `finiteModulus_apply`. These constructions split the
product in `RealProductNorm`. By `finiteModulus_support` both products
have finite multiplicative support. Splitting the places into disjoint
sets gives `truncated_mul_omitted`, so `truncated_eq_iff` tests equality
with the full product by \(D_T(x)=1\). This tests the product of the
omitted terms, allowing cancellation among them. For finitely many
prescribed lifts `exists_truncation` takes the union of their supports.
Every finite superset works simultaneously.

## Measured comparison

Assume that the embedding \(r\) of a finite index set enumerates all
infinite places, each real with nonsquare image of \(d\). The real
comparison character is the product of the smooth relative norm moduli
on `principalPairs`. Multiplying it by \(B_T(x)\) gives \(D_T(x)^{-1}\)
by `principal_product` and the splitting above (`truncated_character`).

The interpolation results use a nonempty real index set and nonsquare
\(d\) over \(K\). The open window \(W\) in the coordinates at a finite
set \(S\) determines the finite tuples `LocalRow d W`. The set \(T\)
used for compensation can be chosen independently of \(S\). Use a
finite injective family \(z_j\) of real tuples with zero imaginary parts
and the singular measures \(A\). The finite family of units \(x_k\)
must project by the Hilbert map at the real places to \(z_{\pi(k)}\).
Regular rows use the principal pairs from `sampleUnit`. Assume Haar
measures on the real groups and tori, non-norm representatives \(u_i\),
and compatibility of the regular orbital measures with these Haar
measures. Each \(\chi_i\) satisfies `IsChi`, and the root parameter of
\(\chi_i\) times \(\theta_i\) pulled back by the Hilbert map is one.

`truncatedMass` multiplies the coefficient \(c_k(w)\) by \(B_T(x_k)\).
Fix any unit rescaling \(Q\) on the regular samples. Given genuine
interpolation for \(p,c\), `truncated_cancellation_iff` says that the
auxiliary interpolation with this rescaling and the truncated masses
holds exactly when, for every finite tuple \(w\) and every \(j\),
\[
 \sum_{\pi(k)=j} c_k(w)\bigl(D_T(x_k)^{-1}-1\bigr)=0 .
\]
This follows from `finite_cancellation_iff` because `principal_weight`
gives weight one on each chosen lift. When the finite tuple space is
nonempty, `truncated_all_iff` applies `finite_all_iff` to all finitely
supported coefficient families \(p,c\). Preservation of every genuine
interpolation is then equivalent to \(D_T(x_k)=1\) for each \(k\).
The freedom in \(Q\) concerns interpolation. These equivalences make
no assertion of pointwise equality of rescaled orbital rows.
