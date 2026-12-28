# Changing the real presentation on a common set of global samples

`genuineRows` and `auxiliaryRows` pair real orbital integrals and test values
with a finite factor \(E(y,v)\) at the same regular global norm-one point \(v\).
The real tests use the root cover and the auxiliary extension, respectively.
The corresponding `genuineValues` and `auxiliaryValues` prescribe the
source Jordan orbital sums with coefficients \(p\) and the target sums of
lifted evaluations with coefficients \(c\). Interpolation means exact
agreement on each finite list of tests by a common finite linear combination
of samples.

`coupled_genuine_iff` specializes `coupled_lifted_iff` using `root_eq`.
Take a nonsquare radicand over a number field and a nonempty finite family
of distinct real places at which it remains nonsquare. At each such place
choose a representative \(u_i\) outside the local norm subgroup, a Haar
measure on \(\mathrm{SL}_2(\mathbb R)\), a torus measure and regular
quotient measures satisfying `CompatibleOrbits` for these measures.
The sampling region at the selected finite places is open and \(E\)
satisfies `FiniteContinuous` in those coordinates. Use a finite family of
distinct real singular tuples \(z_j\) with Jordan measures `A`. The pairs
\(\sigma(v)\) and \(b_j\) project respectively to the real sample \(v\)
and to \(z_j\). Then interpolation is equivalent to both conditions below.

* For each \(y\), `rootCoefficients` applied to \(c(y,-)\) gives \(p(y,-)\).
* For each singular index \(j\), the finite rows interpolate \(c(-,j)\).

The algebraic comparison `coupled_comparison_iff` uses `coupled_equiv_iff`
with the identity on source tests and `compare` on target tests. Assume
smooth auxiliary characters \(\rho_i\), `IsChi` for each \(\chi_i\) and
the parameter identity
\(\mathrm{rootParameter}(\chi_i,x)\,\theta_i(\mathrm{hilbertMap}(x))=1\)
for every unit \(x\). The sample character then multiplies the
whole row by a unit. At the prescribed pairs \(b_j\), `read_compare`
changes each auxiliary coefficient to \(c(y,j)\,\mathrm{character}(\rho,b_j)\)
on the genuine side. This step needs neither continuity of \(E\) nor
compatibility of measures.

`coupled_units_iff` absorbs a unit depending on the sample and common to
all \(y\) into the interpolation weights. Retain all hypotheses of the
measured criterion and the algebraic comparison above, including the
non-norm representatives. Assume also that the torus measures are Haar
and that genuine interpolation holds. Then `compensation_iff` uses the comparison and
injectivity of `rootCoefficients` to determine the auxiliary coefficients
uniquely. They satisfy
\(c'(y,j)\,\mathrm{character}(\rho,b_j)=c(y,j)\), even after such a
rescaling of the finite rows. These are finite-place sampling results for
the real elliptic model. They do not construct an adelic transfer.
