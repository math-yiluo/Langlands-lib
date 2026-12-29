# Common singular orbital coefficients for quadratic comparisons

Let \(K\) be totally real and \(L=K(\sqrt d)\) a quadratic field with
\(d\) nonsquare at every real place. Take a finite, nonempty indexing
\(r\) of all the real places without repetitions. For each local norm-one
torus take a continuous character \(\theta_i\) satisfying
\(\theta_i(-1)=-1\). The smooth auxiliary family and the χ-data used in
the classical comparison are both `polarFamily r d θ`. The central sign
gives `IsChi` and `polarFamily_parameter` gives the squared root parameter
identity.

For a Hecke character \(\xi\) of \(L\), `finiteCorrection` is the product
\(F_\xi(x)\) of all its finite components on \(x\in L^\times\).
`FiniteNormalization` asks that
\[
    F_\xi(x)^2=\prod_i\theta_i(v_i)
\]
for every regular global sample \(v\) in the specified set and every
principal lift \(x\) whose Hilbert image has real projections \(v\).
`exists_finiteNormalization` obtains one character with the prescribed
polar components satisfying this condition for every set of samples,
using `exists_polarProduct_finite`.

## Comparing interpolation in the two presentations

Test the normalization using a neighbourhood \(V\) of the coordinates of
some tuple of local torus points at finitely many finite places \(T\) of
\(K\). The interpolation problem has its own finite places \(S\) and
coordinate set \(W\). For finite index sets \(J,H\), fix central tuples
\(z_j\) (all imaginary coordinates zero), singular measures \(A\) as in
`Measures`, and finitely supported complex masses \(c_k\) on `LocalRow d W`.
Write \(X_v\) and \(x_k\) for extension units used on regular samples and
target terms respectively.

`FiniteOrbitInterpolation` uses the auxiliary rows with scale
\(F_\xi(X_v)\) at sample \(v\), and multiplies each target mass by
\(F_\xi(x_k)\) **before** collecting terms. It asks for exact interpolation
on finite sets of source and target tests with the given source coefficients
\(p_{j,b}\). The real parameters \(a,t,s,u\) are tuples of real units,
and \(\nu\) supplies the regular measures.

`finiteOrbitInterpolation_iff` identifies this with genuine interpolation
using \(p,c\) and any other lifts with the same respective real Hilbert
projections. The proof uses `quadraticSampleComparison_finite_iff` to
recover the unsquared correction on all lifts. `polarProduct_cancel` and
`corrected_interpolation_iff` then cancel the sample factors and undo the
mass rescaling. This step needs no compatibility of the regular measures.

## Measured formula and uniqueness

Suppose \(W\) is open, the central tuples are distinct and \(\pi:H\to J\)
assigns each target term to a tuple. Require the real Hilbert projections
of \(X_v,x_k\) to be \(v,z_{\pi(k)}\) respectively. Take Borel Haar
measures \(\mu_i\) on \(\mathrm{SL}_2(\mathbb R)\), torus measures
\(dt_i\), and \(u_i\) outside the local norm subgroup. Assume
`CompatibleOrbits` for \(\mu_i,dt_i\) and the regular measures at every
regular point. With \(D=\texttt{factors}\ \mu\ dt\ (\texttt{realLambda}\circ a)\ t\),
`finiteOrbitInterpolation_measured_iff` gives the exact criterion
\[
   p_{j,b}(w)=
     \left(\sum_{\pi(k)=j} c_k(w)\right)
     \prod_i \frac{\operatorname{sign}(b_i)D_i}{A_{j,i,b_i}.\mathrm{scale}}
\]
for each finite row \(w\), central index \(j\), and tuple of Boolean
orbit labels \(b\). This follows from `finite_genuine_iff` and the unit
weight of the principal sections.

Given one choice of lifts of \(z_{\pi(k)}\), `existsUnique_finiteOrbitInterpolation`
proves that a single family \(p\) works simultaneously for all the indicated
\(\theta,T,V,\xi,X,x,s\), with \(a,t,u,\nu,A,c\) fixed. The proof takes
the unique genuine coefficients for the reference lifts and `sampleUnit`.
For uniqueness it specializes to the inverse restrictions of `realChi`,
chooses a realizing Hecke character and uses the empty set of normalization
places. The assertion concerns interpolation of singular orbital values
with the prescribed rescaling of the auxiliary target masses.
