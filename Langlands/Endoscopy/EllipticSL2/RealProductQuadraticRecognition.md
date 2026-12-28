# Recognizing the real χ-data restriction from principal lifts

Let \(K\) be a number field and \(L=K(\sqrt d)\) a quadratic field. Fix a
finite nonempty family of distinct real places of \(K\) where \(d\) is negative.
Write \(\xi_i\) for the oriented component `quadraticReal` of a Hecke character
\(\xi\) of \(L\) at the place above \(i\), and \(T_i\) for the local norm-one
torus. The complementary product \(C(x)\) on \(x\in L^\times\) uses the
remaining infinite places and all finite places of \(L\) as in
`RealProductQuadraticHecke`.

Use the real projections \(v\) of regular global norm-one points with
coordinates in \(W\) at a finite set \(S\) of finite places of \(K\).
For the recognition results \(W\) contains a neighbourhood of the coordinates
of a tuple of local norm-one points. The tuple itself can be singular.
For continuous characters \(\theta_i:T_i\to\mathbb C^\times\),
`QuadraticSampleComparison` asks for

\[
 C(x)^2=\prod_i\theta_i(v_i)
\]

for each such \(v\) and every principal lift \(x\) whose Hilbert image
\(x/\bar x\) projects to \(v\).

`quadraticSampleComparison_iff` proves that this holds precisely when
each \(\xi_i\) is trivial on positive real scalars and
\(\theta_i=(\xi_i|_{T_i})^{-1}\) for every \(i\).
`quadraticChi_recognition_iff` augments the test by
\(\theta_i(-1)=-1\) at **each** place. The combined test is equivalent to
`IsChi` for the \(\xi_i\) together with the same formula for \(\theta_i\).
The involution is evaluated on the continuous characters. It need not occur
as a regular sample.

## Proof

1. Fix a lift \(x\) and vary it by \(a\in K^\times\) with finite
   coordinates in any neighbourhood of the coordinates of \(1\) at a finite
   set of places. By `quadraticComplement_mul` and `quadraticComplement_scalar`,
   invariance of the square forces the product of the selected scalar
   characters to have square \(1\) on those diagonal scalars.
   `dense_realScalars` and continuity extend the equality to arbitrary tuples
   of real units. Varying one coordinate shows that each restriction has
   square \(1\), equivalently that it kills all positive scalars because these
   are precisely the nonzero real squares.
2. By `real_norm_range`, each such component kills norms. Thus
   \(\xi_i(\bar y)=\xi_i(y)^{-1}\) and
   \(\xi_i(y)^2=\xi_i(y/\bar y)\). Applying `quadraticComplement_eq` gives
   the required identity with the inverse restrictions on every lift.
   This also proves the converse in `quadraticComplement_sq_window_iff`.
3. Under positive scalar triviality, equality on any section gives equality
   of two continuous products on `globalSamples`. Extend it by
   `dense_globalSamples_of_local` and specialize to a single nonidentity
   coordinate. This proves `quadraticPositive_section_iff` and identifies
   every \(\theta_i\). In particular `quadraticSampleComparison_section_iff`
   reduces the entire test to one lift per sample and invariance of the
   square under the scalar changes of step 1 over just one sample.
4. Inverse restriction at \(-1\) recovers the value of \(\xi_i\) at the
   negative scalar \(-1\). Triviality on positive scalars and value \(-1\)
   here give the real sign character by `localStatement`. Conversely
   `quadraticComplement_sq` and `quadraticTorus_minusOne` give both tests.

This derives the converse to the real comparison in `RealProductQuadraticChi`
using weak approximation and the local norm calculation. It tests the
selected components of a given global character and makes no assertion
about extending prescribed components to a global character.
