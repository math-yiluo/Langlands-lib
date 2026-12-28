# Exact comparison of principal orbital rows

Use a number field \(K\) and a finite family of distinct real places
exhausting all its archimedean places. The radicand \(d\) remains
nonsquare at each. The auxiliary character at every real place is the
modulus of the relative norm. `smoothModulus` gives the required
smoothness. `principalComparison` preserves the group tests and the
Schwartz–Bruhat tests at a finite set \(S\) of finite places, and
transports each genuine target test to its auxiliary version.

For a global quadratic algebra unit \(x\), use the pairs of section lifts
`principalPairs` from `RealProductNorm`. Put
\[
  Q(x)=\prod_{v\ \mathrm{finite}} |\operatorname{N}_{E/K}(x)|_v .
\]
This `finiteProduct` includes all finite places, even those outside \(S\).
By `principal_product` it cancels the product of the real comparison
characters on the pairs. Each genuine section weight is one by
`liftSign_section`.

Suppose `IsChi` holds for every \(\chi_i\) and
\(\mathrm{rootParameter}(\chi_i,y)\,\theta_i(\mathrm{hilbertMap}(y))=1\)
for all local units. `principal_rows_eq` allows any assignment \(X\)
of global extension units to the real samples. Multiplying each
auxiliary sample by \(Q(X(v))\) gives **equality** with the corresponding
genuine row after transport of tests. The proof uses `auxiliary_eq` on
source tests and `read_compare` on target tests. `principal_values_eq`
keeps the source Jordan sums fixed and multiplies each prescribed target
mass by \(Q(x_k)\) for its assigned global unit \(x_k\). This gives the
same equality on prescribed values by scalar linearity and `read_compare`.
The finitely supported coefficients in the finite coordinates are otherwise
arbitrary. `principal_interpolation_iff` now follows by reindexing tests.
These algebraic identities do not require the assigned pairs to project
to the particular tuples, or compatibility of measures.

For the measured assertion `principal_measured_iff`, assume \(d\) is
nonsquare in \(K\), the real family is nonempty and the region \(W\)
of finite coordinates is open. Use distinct singular real tuples \(z_j\)
with Jordan measures, Haar group measures, torus measures, non-norm
representatives and compatible regular quotient measures. For each
prescribed index \(k\), require that \(x_k/\bar x_k\) projects to
\(z_{\pi(k)}\) at the real places. At the samples `sampleUnit` chooses
global lifts by surjectivity of `hilbertMap`. Since one real embedding
already determines the point, `sampleUnit_index` shows these lifts recover
the very same global row.

For all local norm-one tuples \(w\) in \(W\), let \(p_{j,e}(w)\) be
the Jordan coefficients indexed by a sign vector \(e\), and \(c_k(w)\)
the target coefficients before multiplication by \(Q(x_k)\). Auxiliary
interpolation with the indicated multipliers holds exactly when

\[
 p_{j,e}(w)=\left(\sum_{\pi(k)=j}c_k(w)\right)
 \prod_i \frac{\operatorname{sign}(e_i)\operatorname{factor}
    (\mu_i,dt_i,\mathrm{realLambda}(a_i),t_i)}
    {\operatorname{scale}(A_{j,i,e_i})}
\]

for every \(w,j,e\). This is `finite_genuine_iff` after the equality of
rows and values and the removal of the section weights. The finite tests
here probe norm-one coordinates. The formula makes no assertion about
general adelic orbital integrals.
