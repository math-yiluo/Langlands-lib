# Comparing orbital rows with a complementary product

Fix a number field \(K\), \(d\in K\), and a finite family \(r\) of distinct
real places where \(d\) is nonsquare. For each selected place take an auxiliary
character \(\rho_i\) on the local quadratic units whose complex values belong
to `smoothUnits`. Suppose \(C\) is a function on global quadratic units with
values in \(\mathbb C^\times\) satisfying
\[
 C(x)\,\operatorname{character}(\rho)(\operatorname{principalPairs}(r,x))=1
 \quad\text{for all }x.
\]
For \(d\) nonsquare in \(K\), a Hecke character of \(K(\sqrt d)\) supplies
precisely such data by `smoothQuadraticReal` and `quadratic_product`.

## Comparison

`principalTestEquiv` applies `compare` at the real target and leaves the
real source and finite Schwartz–Bruhat tests unchanged. Use the same
parameters \(a,t\), representatives \(u\), regular measures \(\nu\), and
auxiliary parameter \(s\) as in `auxiliary_eq`. For each \(i\) assume
`IsChi` for \(\chi_i\) and the identity
\(\operatorname{rootParameter}(\chi_i)(y)\theta_i(y/\bar y)=1\) for
every local quadratic unit \(y\).

* In `corrected_rows_eq`, multiply the finite test evaluation at a row
  \(v\) by \(C(X(\operatorname{index}(r,v)))\), using the global unit
  \(X\) assigned to each sample. This cancels the real character factor
  from `auxiliary_eq` or `read_compare` on the two summands of the test space.
* In `corrected_values_eq`, keep the source coefficients \(p\) and use
  `genuineMass` on the target. For a finite index set \(H\), lifts \(x_k\)
  and finitely supported auxiliary coefficients \(c_k\), the genuine
  coefficient is \(c_k/C(x_k)\). This follows term by term from
  `finiteDistribution_smul` and `read_compare` and needs no chi-data.
* `corrected_interpolation_iff` combines these identities by reindexing the
  tests. The genuine sample lifts and genuine target lifts may independently
  be replaced by lifts with the same respective projected real Hilbert
  images by `principal_roots_congr`. The denominators still use the
  auxiliary lifts.

These comparisons use the indicated finite samples and tests and impose
no compatibility condition on the measures.

## Measured criterion

`corrected_measured_iff` assumes a nonempty real family, \(d\) nonsquare in
\(K\), an open finite window \(W\), and distinct central tuples \(z_j\)
with vanishing imaginary coordinates and given cone measures \(A\).
The lifts \(X\) project to the sample points and \(x_k\) projects to
\(z_{\pi(k)}\) for a map \(\pi:H\to J\) of finite sets. The \(u_i\) are
non-norm representatives. Use Borel measurable structures on the real
groups with Haar measures \(\mu_i\), measurable tori with measures \(dt_i\),
and assume `CompatibleOrbits` for every regular measure in \(\nu\).
Then auxiliary interpolation holds exactly when for every finite row \(w\)
the source coefficients are `weights` with the given \(A\) and factors
\(\operatorname{factors}(\mu,dt,\operatorname{realLambda}\circ a,t)\)
applied to
\[
 j \longmapsto \sum_{\pi(k)=j}\frac{c_k(w)}{C(x_k)}.
\]
This follows by `finite_genuine_iff` and `principal_weight`.
`quadratic_measured_iff` specializes the result to the quadratic Hecke
character above, with all finite and unselected infinite factors included
in \(C\). The criterion concerns interpolation of these sampled orbital
rows. It makes no assertion of general adelic transfer.
