# Descent of complementary Hecke products

Let \(K\) be a number field, \(d\) a nonsquare in \(K\), and
\(L=K(\sqrt d)\). Fix a nonempty finite family of distinct real places
\(r_i\) of \(K\) at which \(d\) remains nonsquare. Write \(\xi_i\) for the
oriented local characters `quadraticReal` of a Hecke character \(\xi\) of
\(L\), and \(C\) for `quadraticComplement`. Thus \(C\) includes the finite
places of \(L\) and the infinite places outside the selected family.

For any fixed \(x\in L^\times\), `quadraticComplement_fibre_iff` and
`quadraticComplement_descent_iff` give the equivalence of these conditions.

* \(C(y)=C(x)\) whenever \(y/\bar y=x/\bar x\).
* Every \(\xi_i\) is trivial on \(\mathbb R^\times\).
* For each \(i\) there is a unique continuous character \(\theta_i\) of
  the local norm-one torus with \(\theta_i(z/\bar z)=\xi_i(z)\).

Here the bar denotes the quadratic involution. When the last condition
holds, `quadraticComplement_of_descent` evaluates \(C(y)\) for **all**
\(y\in L^\times\) as the inverse of the product of the \(\theta_i\) on
the real images of \(y/\bar y\). Triviality on scalars is the entire
restriction imposed on the individual local characters by the criterion.

## Derivation

`quadratic_product` and `auxiliaryMu_section` express \(C\) as the
inverse selected product, giving multiplicativity. Its restriction to
\(K^\times\) is the inverse of `quadraticScalarProduct` on the real
scalar coordinates. This last product is continuous by local smoothness
and continuity of the scalar inclusions. In `quadraticComplement_window_iff`
it suffices to test \(C(a)=1\) on \(a\in K^\times\) whose coordinates at
any prescribed finite set of finite places of \(K\) lie in a fixed
neighbourhood of a point. By `dense_realScalars` the product is then
identically one. Varying one coordinate at a time isolates each restriction.
The converse follows by multiplication.

Taking the unrestricted window and using `hilbertMap_eq_one_iff` on
\(y/x\) gives the fibre criterion. For local descent, apply the
surjectivity in `auxiliaryDual_bijective` with trivial twist. Surjectivity
of the Hilbert map gives uniqueness, and its kernel contains all scalars.
Finally `mapTorus_hilbertMap` identifies the arguments of the descended
characters. These are consequences of the stated product formula and local
character comparison. They require no assertion that arbitrary families of
local characters extend to Hecke characters.
